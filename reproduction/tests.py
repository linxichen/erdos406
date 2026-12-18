"""Small controls and complete output checks. Use python3 tests.py in this directory."""
from collections import Counter
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory
import sys

def centers(P):
    return {(a,r) for a in (0,-1,-3,2,8) for r in range(3 if a in (-1,8) else 2,P+2)}

def weight(x):
    w=0
    while x:
        x,d=divmod(x+1,3)
        w+=d!=1
    return w

# Independent trit-by-trit slow search. Retain only the output residue.
def direct(a,r,P,W):
    M=3**(r+1+P)
    y=pow(-2,a,M)
    nodes=[(y,W-weight(a))]
    D=3**(r+1)
    for i in range(P):
        children=[]
        for digit in ((1,-1) if i==0 else (0,1,-1)):
            f=pow(-2,digit*3**(r+i),M)
            for y,w in nodes:
                if abs(digit)>w: continue
                z=y*f%M
                if z//D%3!=2:children.append((z,w-abs(digit)))
        nodes=children
        D*=3
    return len(nodes)

def is_clean(x):
    while x:
        if x%3==2:return False
        x//=3
    return True

def controls():
    assert {i for i in range(27) if is_clean(pow(-2,i,81))}=={0,2,8,15,18,20,24,26}
    with TemporaryDirectory() as folder:
        for P,W in ((10,6),(40,7)):
            source=Path('search.cpp').read_text()
            assert source.count('P=160,')==1
            f=Path(folder)/'test.cpp'
            f.write_text(source.replace('P=160,',f'P={P},'))
            exe=Path(folder)/'test'
            run(['g++','-O3','-std=c++17','-fopenmp',str(f),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
            proc=run([str(exe),str(W)],stdout=PIPE,stderr=PIPE,text=True,env={'OMP_NUM_THREADS':'1'})
            assert proc.returncode==1 and 'SURVIVOR' in proc.stderr
            bycase={}
            for line in proc.stdout.splitlines():
                _,a,r,_,_,_,count,_=line.split()
                bycase[int(a),int(r)]=int(count)
            assert set(bycase)==centers(P)
            for (a,r),got in bycase.items():
                want=direct(a,r,P,W)
                assert got==want,(a,r,P,W,got,want)
            print('Control passed:',P,W,len(bycase),'cases,',sum(bycase.values()),'surviving prefixes')
    run([sys.executable,'three.py'],check=True)

def check_balanced(file):
    cases=set()
    visits=Counter()
    for line in Path(file).read_text().splitlines():
        w,a,r,v,anchors,top,s,time=line.split()
        pair=int(a),int(r)
        assert w=='16' and int(s)==0 and pair not in cases
        assert 0<int(anchors)<=int(v) and 5<=int(top)<160
        visits[int(a)]+=int(v)
        cases.add(pair)
    assert cases==centers(160)
    print('Balanced checks:',len(cases),'cases,',sum(visits.values()),'walk calls, zero survivors')
    print('Walk calls by center',visits)

def check_ordinary():
    lines=Path('ordinary18.log').read_text().splitlines()
    cases=set()
    nodes=0
    for row in lines[:-1]:
        a,r,v,depth=[int(s.split('=')[1]) for s in row.split()]
        assert (a,r) not in cases and v>=0 and depth<160
        cases.add((a,r))
        nodes+=v
    required={(a,r) for a in (0,2,8,-1,-3)
              for r in range(3 if a in (8,-1) else 2,{-1:10,-3:11}.get(a,160))}
    assert cases==required and lines[-1].startswith(f'W=18 P=160 K=4 nodes={nodes} ') and lines[-1].endswith(' OK')
    print('Ordinary checks:',len(cases),'cases,',nodes,'nodes, zero survivors')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    controls()
    check_ordinary()
    if len(sys.argv)>1:check_balanced(sys.argv[1])

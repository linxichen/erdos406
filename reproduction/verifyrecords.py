"""Verify every ordinary-sum witness and the balanced example by modular powers."""
from pathlib import Path
import sys

def first_two(n, bound):
    x=pow(2,n,3**(bound+1))
    for i in range(bound+1):
        if x%3==2:return i
        x//=3
    raise ValueError('No 2 in the requested range')

def digitsum(n):
    tot=0
    while n:
        n,rem=divmod(n,3)
        tot+=rem
    return tot

def verify(path):
    cases=set()
    high=[]
    verified=0
    for line in Path(path).read_text().splitlines():
        w,a,r,nodes,anchors,top,survivors,offset,n=map(int,line.split())
        assert (a,r) not in cases and (w,survivors)==(18,0)
        cases.add((a,r))
        assert 95<=offset<=122
        if n==0:
            assert offset==95
            continue
        assert n>8 and n%2==0 and (n-a)%3**r==0 and (n-a)%3**(r+1)
        assert digitsum(n)<=18
        assert first_two(n,r+offset)==r+offset
        verified+=1
        if offset==122: high.append((a,r))
    required={(a,r) for a in (0,2,8,-1,-3)
              for r in range(3 if a in (8,-1) else 2,{-1:10,-3:11}.get(a,160))}
    assert cases==required
    assert sorted(high)==[(0,26),(0,41)]
    print(len(cases),'ordinary cases,',verified,'nonzero witnesses, largest offset 122 at',high)
    n=sum(3**i for i in (26,26,27,28,39,40,43,48,75,86,94,100,104,113,113,127,131,132))
    assert digitsum(n)==18 and first_two(n,148)==148
    plus=(51,72,90,110,111,140,144,148)
    minus=(40,42,47,57,65,96,116,142)
    n=sum(3**i for i in plus)-sum(3**i for i in minus)
    assert n>8 and n%2==0 and n%3**40==0 and n%3**41 and first_two(n,188)==188
    print('Balanced weight 16 example passed, r = 40 and b(n) = 188.')
    assert first_two(3**1000-1,1005)==1005
    print('The exponent 3^1000 - 1 gives b(n) = 1005.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    verify(sys.argv[1] if len(sys.argv)>1 else 'record18.log')

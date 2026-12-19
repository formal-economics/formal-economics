"""Independent rational checks. Each coalition is a bit mask."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise SystemExit('Enable Python assertions.')
ROOT = Path(__file__).resolve().parent
N = 7
P = range(1,N)
players = range(3)
A = {s: tuple(F((s >> i) & 1) for i in players) for s in range(N+1)}

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def inverse(rows):
    n=len(rows)
    m=[list(r)+[F(i==j) for j in range(n)] for i,r in enumerate(rows)]
    for k in range(n):
        j=next((i for i in range(k,n) if m[i][k]),None)
        if j is None:
            return None
        m[k],m[j]=m[j],m[k]
        m[k]=[x/m[k][k] for x in m[k]]
        for i in range(n):
            if i!=k:
                m[i]=[x-m[i][k]*y for x,y in zip(m[i],m[k])]
    return [r[n:] for r in m]

def covers():
    answers=set()
    for basis in combinations(P,3):
        inv=inverse(list(zip(*(A[s] for s in basis))))
        if inv is None:
            continue
        w=dict(zip(basis,map(sum,inv)))
        if min(w.values())>=0:
            answers.add(tuple(w.get(s,F(0)) for s in P))
    for w in answers:
        assert all(dot(w,[A[s][i] for s in P])==1 for i in players)
    return sorted(answers)

def orders(v):
    out=Counter()
    for order in permutations(players):
        s=0
        x=[0]*3
        for i in order:
            t=s|(1<<i)
            x[i]=v[t]-v[s]
            s=t
        out[tuple(x)]+=1
    return out

def average(rows):
    rows=list(rows)
    return tuple(F(sum(c),len(rows)) for c in zip(*rows))

def dividends(v):
    d={}
    for s in range(1,N+1):
        d[s]=v[s]-sum(y for t,y in d.items() if s&t==t)
    return tuple(sum(F(d[s],s.bit_count()) for s in d if s>>i&1) for i in players)

corners=[(b,inverse([A[N],*(A[s] for s in b)])) for b in combinations(P,2)]
def core(v):
    points=set()
    for b,inv in corners:
        if inv is None:
            continue
        rhs=(v[N],v[b[0]],v[b[1]])
        x=tuple(dot(r,rhs) for r in inv)
        if all(dot(A[s],x)>=v[s] for s in P):
            points.add(x)
    return points

def primal_bases(a,b):
    # Fourth unknown is the repair cost. Its coefficient differs by constraint.
    rows={s:A[s]+(F(b),) for s in P}
    rows[N]=A[N]+(F(-a),)
    for B in combinations(P,3):
        inv=inverse([rows[N],*(rows[s] for s in B)])
        if inv:
            yield (N,*B),inv

def primal(v,a,b,bases,rate,pts):
    if rate==0:
        return bool(pts)
    for B,inv in bases:
        z=[v[s] for s in B]
        if dot(inv[-1],z)!=rate:
            continue
        x=[dot(r,z) for r in inv[:-1]]
        assert sum(x)==v[N]+rate*a
        if all(dot(A[s],x)+rate*b>=v[s] for s in P):
            return True
    return False

def sweep():
    W=covers()
    assert len(W)==5
    directions={(a,b):list(primal_bases(a,b)) for a,b in [(1,0),(0,1),(1,1)]}
    convex=stable=total=0
    for vals in product((-1,0,1),repeat=7):
        total+=1
        v=(0,)+vals
        M=orders(v)
        phi=average(M.elements())
        assert phi==dividends(v) and sum(phi)==v[N]
        pts=core(v)
        stable+=bool(pts)
        if all(v[s]+v[t]<=v[s|t]+v[s&t] for s in A for t in A):
            convex+=1
            assert set(M)==pts
            for s in P:
                assert (dot(A[s],phi)>v[s])==(v[s]+v[N^s]<v[N])
        quotes=[(dot(w,vals[:6])-v[N],sum(w)) for w in W]
        def rate(a,b):
            return max([F(0)]+[g/(a+b*m) for g,m in quotes])
        C,E,D=(rate(*key) for key in directions)
        assert bool(pts)==(C==0)==(E==0)==(D==0)
        assert C/3<=E<=2*C/3
        if C:
            assert max(C/4,3*E/5)<=D<=C*E/(C+E)
        for (a,b),bases in directions.items():
            assert primal(v,a,b,bases,rate(a,b),pts)
    print(f'Three players, {total} games, {len(W)} balanced vertices, {stable} stable, {convex} convex')
    print(f'{3*total} primal witnesses and dual bounds agree. All order and dividend values agree.')

def cap(n,c,e,s,t):
    return [min(k*c,e,t+k*s) for k in range(1,n)]

def prices(n,z):
    return (max(a/k for k,a in enumerate(z,1)),max(z),
            max(n*a/(n+k) for k,a in enumerate(z,1)))

def intervals():
    count=0
    for n in range(2,16):
        for c in (F(1,3),F(1),F(7,2)):
            for j in range(2,2*(n-1)+1):
                e=c*j/2
                lo=max(n*c/(n+1),n*e/(2*n-1))
                hi=max(n*min(k*c,e)/(n+k) for k in range(1,n))
                assert lo<=hi<=n*c*e/(e+n*c)
                assert (hi==n*c*e/(e+n*c))==((e/c).denominator==1)
                for m in range(11):
                    d=lo+(hi-lo)*m/10
                    assert prices(n,cap(n,c,e,d/n,d))==(c,e,d)
                    count+=1
    print(f'{count} exact cap constructions, 2 to 15 players, including both distance endpoints')

def sharpness():
    for n in range(3,13):
        x=[n-1]+[-1]*(n-1)
        assert sum(x)==0
        worst=[0,0]
        for s in range(1,2**n-1):
            a=sum(x[i] for i in range(n) if s>>i&1)
            v=n-1 if s==3 else (0 if s.bit_count()==1 else min(0,a))
            worst=[max(worst[0],v-a),max(worst[1],v)]
        assert worst==[1,n-1]
    print('Protected singleton example, 3 to 12 players, maximum excess ratio n-1 attained')

def coord(x,y):
    return '({'+str(x)+'},{'+str(y)+'})'

def figures():
    v=tuple(int(s&3==3)+int(s==7) for s in A)
    M=orders(v)
    assert core(v)==set(M)
    phi=average(M.elements())
    flat=average(M)
    assert phi==(F(5,6),F(5,6),F(1,3)) and flat==(F(3,4),F(3,4),F(1,2))
    print('Convex witness, multiplicities',sorted(M.values()),'third coordinate',str(phi[2]),'versus',str(flat[2]))
    lines=[r'\begin{tikzpicture}[x=2cm,y=2cm,font=\small]',
           r'\draw[->,ink] (-.1,0)--(2.4,0) node[right] {$x_1$};',
           r'\draw[->,ink] (0,-.1)--(0,2.35) node[above] {$x_2$};',
           r'\filldraw[teal!9,draw=teal,thick] (0,1)--(0,2)--(2,0)--(1,0)--cycle;']
    for (x,y,_),m in sorted(M.items()):
        label='left' if x==0 else 'below'
        lines.append(r'\fill[ink] '+coord(x,y)+f' circle (2pt) node[{label}=3pt] {{$'+str(max(x,y))+r'\;(\times '+str(m)+')$};')
    for pt,col,pos,txt in [(phi,'teal','(2.2,1.6)',r'$\phi_3=1/3$'),(flat,'rust','(2.2,.65)',r'$\bar x_3=1/2$')]:
        xy=coord(*pt[:2])
        lines.append(r'\fill['+col+'] '+xy+r' circle (2.5pt);')
        lines.append(r'\draw['+col+'] '+xy+' -- '+pos+' node[right] {'+txt+'};')
    (ROOT/'vertices.tex').write_text('\n'.join(lines+['\\end{tikzpicture}'])+'\n')
    n,c,e=6,F(1),F(5,2)
    lines=[r'\begin{tikzpicture}[x=9cm,y=1.5cm,font=\small]',
           r'\draw[->,ink] (0,0)--(1.1,0) node[right] {$s$};',
           r'\draw[->,ink] (0,0)--(0,2.9) node[above] {$t$};']
    for j in range(1,6):
        lines.append(r'\draw[ink!12] (0,'+str(j/2)+') node[left,ink] {'+str(j/2)+'}--(1,'+str(j/2)+');')
    for j in range(1,5):
        lines.append(r'\draw[ink!12] ('+str(j/4)+',0) node[below,ink] {'+str(j/4)+'}--('+str(j/4)+',2.5);')
    X=[F(0),F(3,8),F(1,2),F(1)]
    lower=[coord(s,max(c-s,e-5*s)) for s in X]
    upper=[coord(s,max(min(k*c,e)-k*s for k in range(1,n))) for s in X]
    lines += [r'\fill[teal!12] '+'--'.join(lower+upper[::-1])+'--cycle;',
              r'\draw[rust,very thick] '+'--'.join(lower)+';',
              r'\draw[teal,very thick] '+'--'.join(upper)+';',
              r'\draw[dashed,ink] (0,0)--(.45,2.7) node[above] {$t=6s$};',
              r'\node[teal] at (.73,1.6) {Guaranteed};',
              r'\node[rust] at (.18,.24) {Impossible};']
    for d in [F(15,11),F(5,3)]:
        lines.append(r'\fill[ink] '+coord(d/n,d)+' circle (2pt);')
    (ROOT/'policy.tex').write_text('\n'.join(lines+['\\end{tikzpicture}'])+'\n')

if __name__=='__main__':
    sweep()
    intervals()
    sharpness()
    figures()
    print('PASS. Regenerated vertices.tex and policy.tex.')

"""Verify the plane incidence assumptions and sharpness example."""
from collections import Counter
from itertools import combinations, product

def check(test, what):
    if not test:
        raise AssertionError(what)

def generate():
    points = list(product(range(5),repeat=3))
    # A normalized direction has first nonzero entry 1.
    directions = [v for v in points[1:] if next(a for a in v if a) == 1]
    check(len(directions)==31,'directions')
    lines = {frozenset(1+sum(w*((x+t*y)%5) for w,x,y in zip((25,5,1),p,d))
                       for t in range(5)) for p in points for d in directions}
    planes = {frozenset(i for i,p in enumerate(points,1)
                        if sum(x*y for x,y in zip(p,d))%5==a)
              for d in directions for a in range(5)}
    check((len(lines),len(planes))==(775,155),'geometry')
    return lines, planes

def incidence(P, L):
    check(len(P)==25 and len(L)==30 and all(len(l)==5 and l<=P for l in L),'sizes')
    check(all(sum(p in l for l in L)==6 for p in P),'pencil degree')
    check(Counter(pair for l in L for pair in combinations(sorted(l),2))==
          Counter(combinations(sorted(P),2)),'point pairs')
    check(all(len(l & m)<=1 for l,m in combinations(L,2)),'line pairs')

def main():
    lines,planes=generate()
    for p in planes:
        incidence(p,[l for l in lines if l<=p])
    print('155 planes, 775 lines, 4650 plane-line incidences')
    print('46500 point pairs and 67425 line pairs checked within planes')
    p=frozenset(range(1,26))
    rows=sorted((l for l in lines if l<=p),key=sorted)
    # Replace a line by another valid line while retaining the line count.
    try:
        incidence(p,rows[:-1]+[rows[0]])
    except AssertionError:
        print('Rejected duplicate-line substitution')
    else:
        raise AssertionError('bad incidence accepted')
    # Small sharpness example, obtained by enumerating local 11-point sets.
    chosen=next(frozenset(c) for c in combinations(sorted(p),11)
                if all(len(l.intersection(c))<=3 for l in rows))
    check(len(chosen)==11 and all(len(chosen & l)<=3 for l in lines),'sharpness')
    check(all(any(len((chosen|{x}) & l)>3 for l in rows) for x in p-chosen),'extensions')
    print('11-point witness',sorted(chosen),'all 14 single-point extensions rejected')

if __name__=="__main__":
    main()

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s seven one-defect king-strip recurrences (OEIS A229578)

## Original statement

    Let $T(n,k)$ count the colourings in the definition below, and put $a_k(n)=T(n,k)$. Do all seven recurrences recorded empirically in OEIS A229578 hold for every natural height $n$ in their stated ranges?
    
    For width $1$, the proposed recurrence is
    $$
    a_1(n)=8a_1(n-1)-22a_1(n-2)+24a_1(n-3)-9a_1(n-4),\qquad n>6.
    $$
    
    For width $2$, it is
    $$
    a_2(n)=4a_2(n-1)-4a_2(n-2),\qquad n>3.
    $$
    
    For width $3$ at every $n>5$, and separately for each width $k\in\{4,5,6,7\}$ at every $n>7$, it is
    $$
    a_k(n)=6a_k(n-1)-13a_k(n-2)+12a_k(n-3)-4a_k(n-4).
    $$
    
    All arithmetic on the counts is in $\mathbb{Z}$.

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229578 (2013). NAME defines the count and FORMULA lists the seven empirical column recurrences.

## Definitions and assumptions

    For positive integers $n,k$, use an $n\times k$ rectangular grid with free boundaries. A bond joins two cells one horizontal, vertical or diagonal king move apart. Include both diagonal directions and count each unordered bond once. A colouring assigns each cell one of $0,1,2,3$. It has exactly one defect if exactly one bond has equal colours at its two cells.
    
    Read the cells from left to right within each row, with rows taken from top to bottom. The distinct colours in order of first appearance must form an initial segment of $0,1,2,3$. This convention counts each colour-relabelling class once and does not require all four colours to appear. Cell positions are kept fixed.

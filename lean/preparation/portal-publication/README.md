# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s recurrence conjectures for the other listed columns of OEIS A228506

## Original statement

    For the literal array counts defined below, establish the empirical recurrences and recurrence orders in the remaining explicitly listed columns of OEIS A228506. Write $a_k(n)=T(n,k)$.
    
    $$
    \begin{aligned}
    a_1(n)&=a_1(n-1)+a_1(n-2) &&(n\ge 3),\\
    a_2(n)&=a_2(n-1)+2a_2(n-2) &&(n\ge 3),\\
    a_3(n)&=2a_3(n-1)+3a_3(n-2)-2a_3(n-3) &&(n\ge 4),\\
    a_5(n)&=2a_5(n-1)+16a_5(n-2)+a_5(n-3)\\
    &\quad-27a_5(n-4)+a_5(n-5)+4a_5(n-6) &&(n\ge 7).
    \end{aligned}
    $$
    
    The entry gives the empirical order $8$ for column $6$ and order $14$ for column $7$. Establish these recurrence orders for $(k,d)\in\{(6,8),(7,14)\}$. For each pair, there must exist fixed integer coefficients $c_1,\ldots,c_d$ with $c_d\ne 0$ such that
    
    $$
    a_k(n)=\sum_{i=1}^{d}c_i a_k(n-i)\qquad\text{for every }n\ge d+1.
    $$
    
    The order is understood as least possible. For every integer $e$ with $1\le e<d$, no choice of $e$ fixed integer coefficients gives a recurrence valid at every index $n\ge e+1$. The original entry specifies only the orders for these two columns, leaving their coefficients to be determined.
    
    The first two equalities are elementary cases, included to retain the full list of empirical assertions for the other explicitly specified columns.

## Source or original work

    R. H. Hardin, OEIS A228506, entry dated August 23, 2013. See the array definition, empirical column formulas and the cross-references for the first two columns. The empirical formula block in the recovered entry has no separate contributor byline.

## Definitions and assumptions

    For positive integers $n$ and $k$, let $T(n,k)$ be the number of binary arrays $A:\{0,\ldots,n-1\}\times\{0,\ldots,k-1\}\to\{0,1\}$ with $A(0,0)=1$. Two distinct cells $(i,j)$ and $(i',j')$ are forbidden to both have value $1$ if
    
    $$
    \max\bigl(|i-i'|,|j-j'|\bigr)=1.
    $$
    
    The rows and columns are labeled and the boundaries are open. All equalities of counts and all recurrence coefficients are interpreted in $\mathbb{Z}$. Each recurrence holds from the first index for which all its arguments are positive. The width-four formulas have their own problem registration.

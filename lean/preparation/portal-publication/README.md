# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ķēniņš–Kiselev Open Problem 3 on skew-symmetric bidifferential operators

## Original statement

    In each of the following cases, does there exist a skew-symmetric bidifferential operator $B$ with polynomial coefficients such that
    
    $$
    x_1^r B(x^n,x^m)=C_r(n,m)x^{n+m}
    $$
    
    for every indicated pair of monomials?
    
    - For Eq. (56), take $r=1$. In each dimension $d\ge 1$, take all pairs of monomials.
    - For Eq. (57), take $d=2$ and $r=2$, with all pairs of bivariate monomials.
    - For the displayed expression in Eq. (59), take $d=2$ and each $r\ge 3$, with all pairs of bivariate monomials. Here $r$ is the degree of the replaced pure power and can occur in the example's setup for any Wronskian order $k\ge r$.
    
    The operator is a finite sum of terms $a_{\alpha,\beta}(x)(\partial^\alpha p)(\partial^\beta q)$ with $a_{\alpha,\beta}(x)\in K[x_1,\ldots,x_d]$. Skew-symmetry means $B(p,q)=-B(q,p)$ for all polynomial inputs $p,q$. Multiplication by $x_1^r$ in the identity expresses the paper's monomial factor $pq/x_1^r$ within the polynomial ring, including pairs with $x_1^r\nmid pq$.

## Source or original work

    Markuss G. Ķēniņš and Arthemy V. Kiselev, Explicit class of finite-dimensional polynomial algebras with Wronskians over $\mathbb R^d$ as $N$-ary Lie brackets: beyond $\mathfrak{sl}(2)$, arXiv:2605.27305v2 (10 July 2026). Open Problem 3, p. 31 (printed and PDF). The referenced formulas are Eq. (56) in footnote 20, Eq. (57) in Example 16, and Eq. (59), all on p. 30.

## Definitions and assumptions

    Work over each of the fields $K=\mathbb R$ and $K=\mathbb C$. Write $p=x^n$ and $q=x^m$ for monomials in $K[x_1,\ldots,x_d]$, where $n,m\in\mathbb N^d$, and put $|n|=\sum_{j=1}^d n_j$ and $|m|=\sum_{j=1}^d m_j$. For a positive integer $r$, define the coefficient in braces by
    
    $$
    C_r(n,m)=
    \left(\prod_{\ell=1}^{r} (|n|-\ell)\right)\left(\prod_{\ell=0}^{r-1}(m_1-\ell)\right)
    -
    \left(\prod_{\ell=1}^{r} (|m|-\ell)\right)\left(\prod_{\ell=0}^{r-1}(n_1-\ell)\right).
    $$
    
    Equation (56) uses $r=1$ and is independent of the Wronskian order $k$. Theorem 16 places this expression in a factorization with $|n|,|m|\le k+1$. Equation (57) uses $d=2$ and $r=2$. Equation (59) proposes the same pattern for the bivariate pure powers $x_1^r$ of higher degree. We use $x_1$ as the coordinate whose pure power is replaced, as in Example 16.

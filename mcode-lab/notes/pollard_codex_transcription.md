# Mathematical passages affected by PDF text extraction

Jordan Pollard and OpenAI Codex, *Counting progression-free subsets at almost every logarithmic scale*, 27 November 2026. This transcription covers the nine lines in the archived text extraction that contain control bytes. Page numbers refer to the printed manuscript. Line numbers refer to the original text file, counting from one. The formulas were checked against the rendered PDF pages. The transcription has evidence label `verified` for correspondence to the PDF. The manuscript's mathematical results have evidence label `paper-only`. [Original PDF](pollard_codex.pdf) · [Original extraction](pollard_codex_excerpt.txt)

### Page 1, Theorem 1, extraction line 10

For fixed $k\ge3$, the manuscript writes $\alpha=1/\lceil\log_2 k\rceil$. Here $r_k(n)$ is the extremal size and $I_k(n)$ counts all progression-free subsets of $[n]$, including the empty set. The displayed bound as $X\to\infty$ is

$$
0\le \frac{1}{\log X}\sum_{n\le X}\frac{1}{n}
\left(\frac{\log_2 I_k(n)}{r_k(n)}-1\right)
\ll_k \frac{\log\log X}{(\log X)^{1-\alpha}}.
$$

### Page 4, appendix, extraction lines 137–138

Write $r=r_k(n)$ and let $I_{k,j}(n)$ count the progression-free subsets of size $j$. For $1\le j\le r$, equation (6) reads

$$
j\log(r/j)\le\log I_{k,j}(n)\le
j\log(r/j)+O_k\!\left(j[\log(er/j)]^\alpha\right).
$$

Unmarked logarithms in the appendix use the natural base. Theorem 1 on page 1 explicitly uses the base-two logarithm of $I_k(n)$.

### Page 4, expected surviving size, extraction line 152

For the random affine image in $\mathbb F_P$, with $P$ prime and the symbols $B,m,q(\lambda)$ as defined in the appendix, the displayed lower estimate is

$$
|B|\frac{m}{P}\left(1-q(\lambda)^{1-k}\frac{m-1}{P-1}\right)
\ge\frac{1}{2}|B|\frac{m}{P}.
$$

### Page 4, iteration, extraction lines 173 and 175

The bound on the logarithm of the number of children of one parent uses the lowercase parameter $\lambda$.

$$
O_k\!\left(r\lambda q(\lambda)\log(e/q(\lambda))\right)
\ll_k r\exp\!\left\{-c_k(\log\lambda)^{1/\alpha}\right\}.
$$

### Page 4, container count, extraction lines 181–182

The upper bound on the number of containers of size at most $2\Lambda r$ uses the threshold $\Lambda$.

$$
\exp\!\left(C_k r\exp\!\left\{-c_k(\log\Lambda)^{1/\alpha}\right\}\right).
$$

### Page 4, last paragraph, extraction line 185

Every $j$-element subset of one extremal $r$-element set is progression-free. The binomial coefficient in the lower-bound argument is

$$
\binom{r}{j}\ge(r/j)^j.
$$

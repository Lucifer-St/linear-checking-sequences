# Named rigidity from two carry readings

[`Carry.named_rigidity`](CarryRigidity.lean) proves $f(i)=\beta(i)$ at every name. It recovers the carry at each name even though the two input readings can be matched independently. The result covers fixed and varying multipliers.

## Inputs

A list $X$ enumerates the names. Each permutation $g$ satisfies `(X.map g).Perm X`, which preserves multiplicities. Functions outside $X$ have no effect.

The reference data `Reference X α β p s` assign $(a,b,c,U,V,T,\lambda)$ to each name. Lean writes `k` for $\lambda$. The pair $(a,b)$ identifies the name. Write $R=\alpha^{-1}$ on the names. The hypotheses are

$$
\begin{aligned}
 c_i&=-a_i-b_i, & 0&\le a_i<2s, & T_i&\in\{0,2s\},\\
 U_i&=\lambda_i a_{Ri}-a_i, & V_i&=b_{Ri}-a_{Ri}+\lambda_i c_i,\\
 b_{\beta i}&=b_i, & a_{\beta i}&=a_i+2b_i-T_i.
\end{aligned}
$$

Lean states the $U,V$ equations at $\alpha i$ to avoid choosing a global inverse. Each $\lambda_i$ is 1 or 2. The theorem allows either of the following conditions.

* `Marked` requires every $\alpha$ cycle to contain at least one position with multiplier 2.
* `OneOrbit` requires a common point reachable from every position by following $\alpha$. This permits all multipliers to be 1.

A competitor supplies a permutation $f$, a carry assignment $\tau$ and two independent matches of positions. Write $L_i=(\lambda_i,U_i,V_i)$. The type `Readings X α β p f τ r z` requires

| Match | Directed successor | Label read |
|---|---|---|
| $r$ | $r f=\beta r$ | $T_{ri}=\tau_i$ |
| $z$ | $z\alpha f=\alpha\beta z$ | $T_{zi}=\tau_i$ and $L_{\alpha\beta zi}=L_{\alpha f i}$ |

On distinct names, matching occurrences of directed cyclic words, including their multiplicities, supplies such permutations by choosing a rotation for each matched pair. Lean takes these position matches as input. It allows different rotations and different matches of repeated words. The $L$ label is read at the target of the second edge. `Readings.source` recovers the source $U,V$ since every position of a closed cover is a target. The field `slope` requires equality of the target multipliers. This is automatic in the constant case and must be justified by the labels in a variable construction.

## Proof

[CarryEnergy.lean](CarryEnergy.lean) defines $C_i=-\lambda_{\alpha i}c_{\alpha i}+V_{\alpha i}$. The weaker `System` assumes only the three edge equations $a_{\alpha i}+U_{\alpha i}=\lambda_{\alpha i}a_i$, $b_{\beta i}=b_i$ and $C_{\beta i}=c_i+T_i$, along with the two permutations. Under these equations `decompose` proves

$$
\begin{aligned}
 E &= \sum_i (a_i+b_i+c_i)^2+\sum_i(a_i-b_i+C_i)^2\\
   &= \sum_i \big[2a_i^2+2a_i V_{\alpha i}\big]\\
   &\quad +\sum_i \big[2b_i^2-2b_iT_i\big]\\
   &\quad +\sum_i \big[c_i^2+(c_i+T_i)^2-2U_i c_i\big].
\end{aligned}
$$

The proof keeps $2a_iV_{\alpha i}$ at $i$, moves the rest of $2a_iC_i$ along $\alpha$, and moves $C_i^2-2b_iC_i$ along $\beta$. The identity permits arbitrary integer multipliers. For constant $\lambda=2$, `decompose_two` rewrites the first sum as $\sum_i[2a_i^2+(a_i+U_i)V_i]$.

[CarryRigidity.lean](CarryRigidity.lean) constructs candidate coordinates $a'_i=a_i$, $b'_i=b_{ri}$ and $c'_i=c_{zi}$ with carry $\tau_i$. The three sums are unchanged, respectively by identity, $r$ and $z$. Thus `energy_eq` and `transfer` force both candidate row sums to vanish at every name. No calculation of a cycle average is needed.

The two zero-sum equations imply $d_i=\lambda_{\alpha i}d_{\alpha i}$ for $d_i=b_i-b'_i$. Both possible multipliers give

$$
 d_i^2-d_{\alpha i}^2=3(d_i-d_{\alpha i})^2 .
$$

Summing proves that $d$ is constant on each cycle. A multiplier 2 forces that constant to vanish. On a single orbit, $\sum_i d_i=0$ already forces it to vanish because $r$ permutes the names. This recovers $b$ and then $c$. The candidate destination has coordinates $(a_i+2b_i-\tau_i,b_i)$. The interval for $a$ admits only the reference carry, proving `recover_carry`. Separation then determines $f$.

## Offline replay

Run `python -B verify.py` in this directory with Lean 4.36.0 on the path, or pass `--lean PATH`. Only the bundled Lean libraries and Python standard library are used. The [script](verify.py) builds three modules in a fresh temporary directory with warnings treated as errors, audits transitive axioms for all 18 public theorems and replays each module using `leanchecker`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Use `--record` to write `replay.log` after a successful check.

[CarryAudit.lean](CarryAudit.lean) includes an eight-name example with four identical first-family words and independent valid matches. It tests constant 2, a single 2, and constant 1. A different permutation passes both carry-only tests when $U,V$ are dropped in the constant-2 case. With the target labels present, the theorem rules it out for every choice of candidate carries and matches.

This proof covers the integer certificate. It does not formalize conversion of serialized words into position matches, existence of grid instances, the binary encoding, the machine construction or its asymptotic length.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wong–Bravyi–Gosset–Liu Conjecture One on the Zero-Phase Lee–Yang Radius

## Original statement

    Let \(G=(V,E)\) be a connected simple graph with \(V=\{1,\ldots,n\}\) and \(n\ge 2\). For \(s\in[0,1)\), put \(\lvert\phi_s\rangle=\lvert 00\rangle+s\lvert 11\rangle\) and define the zero-phase EPR-like Hamiltonian
    \[
    H_s=-\sum_{\{p,q\}\in E}(\lvert\phi_s\rangle\langle\phi_s\rvert)_{p,q}.
    \]
    Each summand acts on the qubits at \(p\) and \(q\) and as the identity on every other qubit.
    
    Let \(\psi\) be a nonzero ground-state eigenvector of \(H_s\), with amplitudes \(\psi_x\) in the computational basis. Define its generating polynomial by
    \[
    f_\psi(z)=\sum_{x\in\{0,1\}^n}\psi_x\prod_{i:\,x_i=1}z_i,\qquad z\in\mathbb C^n.
    \]
    For a real \(r>0\), write \(\psi\in\mathrm{LY}(r)\) when \(f_\psi(z)\ne 0\) for every \(z\in\mathbb C^n\) with \(\lvert z_i\rvert<r\) for all \(i\).
    
    The conjecture asserts that for every such \(G\) and \(s\), there exists \(r>1\) with \(\psi\in\mathrm{LY}(r)\). It further asserts that for every \(0<s<1\), the exact common Lee–Yang radius is \(s^{-1/2}\). In other words, \(\psi\in\mathrm{LY}(s^{-1/2})\) and \(\psi\notin\mathrm{LY}(r)\) for every \(r>s^{-1/2}\).

## Source or original work

    Benjamin Wong, Sergey Bravyi, David Gosset, and Yinchen Liu, Lee-Yang tensors and Hamiltonian complexity, first arXiv version, Section Five point Four, page twenty-one, Conjecture One.

## Definitions and assumptions

    The interaction graph is finite, undirected, simple and connected, with \(n\ge 2\) vertices. The common real parameter satisfies \(0\le s<1\). The exact finite-radius assertion concerns \(0<s<1\).

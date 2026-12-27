# Reconstructing a unitary modular tensor category from closed three-manifolds

This is a Lean formalization of the following statement:

**Theorem.** Two unitary modular tensor categories have identical oriented
Reshetikhin–Turaev partition functions on all closed connected three-manifolds
if and only if they are unitarily ribbon equivalent.
The framing anomalies can be arbitrary.

In the language of a physicist, this work formalizes the reconstruction of **anyonic degrees of freedom from the partition functions of 3d TQFTs**. The formalization takes the Reshetikhin–Turaev surgery formula and several standard results in low-dimensional topology as explicit inputs.

Maintained by:
- Wen-Xin Lai, School of Quantum, University of Chinese Academy of Sciences
- Xiaoping Feng, Zhipu z.ai

## Motivation

- The conjecture proved here was proposed to the authors by a hypothesis discovery system designed by Xiaoping Feng and Wen-Xin Lai, powered entirely by **GLM-5.4**.
- The authors recognized the significance of this problem thanks to the talk by Jacob McNamara at [Strings 2026](https://www.ooguri.caltech.edu/documents/34915/Ooguri_Strings_2026_Concluding_Remarks.pdf#page=27 "Hirosi Ooguri’s concluding remarks, slide 27"). The talk introduced the seminal work of **[McNamara and Zhencheng Wang](https://arxiv.org/abs/2607.01322)**, which establishes a reconstruction theorem for unitary QFTs from their partition functions on closed manifolds.
- The proof presented in this repo was strongly inspired by the reconstruction strategy outlined by **Del Zotto, Gadde and Putrov** in [arXiv:2602.16770](https://arxiv.org/abs/2602.16770). See also their subsequent work [arXiv:2611.07000](https://arxiv.org/abs/2611.07000).
- We are releasing this result now in response to [Anthropic's](https://www.anthropic.com/research/tools-for-a-golden-library) [Lean formalization of quantum topology](https://github.com/formal-math-library/quantum-topology). Our result was obtained prior to their release and does not depend on their formalization. We will announce more details about our discovery process in the future.

## Acknowledgements

We would like to thank Jin Chen, Zhengwei Liu and Qing-Rui Wang for comments on an earlier version of this result. Most of the work on this project was AI-assisted. At present, our understanding of the details of the proof remains very limited.

## References

This is a non-exhaustive list of references relevant to the formalization. We apologize in advance for missing citations and welcome pull requests.

### Inputs to the proof

**[1]** V. G. Turaev. [Quantum Invariants of Knots and 3-Manifolds](https://doi.org/10.1515/9783110221848). Second revised edition, De Gruyter Studies in Mathematics **18**, Walter de Gruyter, Berlin and New York, 2010. [Ch. II, §2](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/turaev5.pdf#page=92).

**[2]** P. Etingof. [On Vafa’s theorem for tensor categories](https://doi.org/10.4310/MRL.2002.v9.n5.a8). *Math. Res. Lett.* **9** (2002), 651–657. [arXiv:math/0207007](https://arxiv.org/abs/math/0207007).

**[3]** M. Bärenz and J. W. Barrett. [Dichromatic state sum models for four-manifolds from pivotal functors](https://doi.org/10.1007/s00220-017-3012-9). *Commun. Math. Phys.* **360** (2018), 663–714. [arXiv:1601.03580](https://arxiv.org/abs/1601.03580). §2.2.2.

**[4]** A. Kitaev. [Anyons in an exactly solved model and beyond](https://doi.org/10.1016/j.aop.2005.10.005). *Ann. Phys.* **321** (2006), 2–111. [arXiv:cond-mat/0506438](https://arxiv.org/abs/cond-mat/0506438). Appendix E.

**[5]** S. Durst, H. Geiges, J. Gonzalo Pérez, and M. Kegel. [Parallelisability of 3-manifolds via surgery](https://doi.org/10.1016/j.exmath.2018.10.006). *Expo. Math.* **38** (2020), 131–137. [arXiv:1808.05072](https://arxiv.org/abs/1808.05072). §2.1.

**[6]** A. Kokkinakis. [Framed braid equivalences](https://doi.org/10.1090/conm/846/16894). *Contemp. Math.* **846** (2026), 67–97. [arXiv:2503.05342](https://arxiv.org/abs/2503.05342). Theorems 4.1 and 5.1.

**[7]** B. Farb and D. Margalit. [A Primer on Mapping Class Groups](https://doi.org/10.1515/9781400839049). Princeton Mathematical Series **49**, Princeton University Press, 2012. Theorem 2.5.

**[8]** S. Friedl, M. Nagel, P. Orson, and M. Powell. [The foundations of four-manifold theory in the topological category](https://nyjm.albany.edu/m/2025/6p.pdf). *NYJM Monographs* **6** (2025). [arXiv:1910.07372](https://arxiv.org/abs/1910.07372). Theorem 5.6.

**[9]** R. D. Edwards and R. C. Kirby. [Deformations of spaces of imbeddings](https://doi.org/10.2307/1970753). *Ann. of Math. (2)* **93** (1971), 63–88. [Corollary 1.2](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/edwakirb.pdf).

**[10]** J. Munkres. [Obstructions to the smoothing of piecewise-differentiable homeomorphisms](https://doi.org/10.1090/S0002-9904-1959-10345-1). *Bull. Amer. Math. Soc.* **65** (1959), 332–334.

**[11]** R. E. Gompf and A. I. Stipsicz. [4-Manifolds and Kirby Calculus](https://doi.org/10.1090/gsm/020). Graduate Studies in Mathematics **20**, American Mathematical Society, 1999. Proposition 4.5.11.

**[12]** K. Habiro. [Refined Kirby calculus for integral homology spheres](https://doi.org/10.2140/gt.2006.10.1285). *Geom. Topol.* **10** (2006), 1285–1317. [arXiv:math/0509039](https://arxiv.org/abs/math/0509039). §3.

**[13]** S. Lambropoulou and C. P. Rourke. [Markov’s theorem in 3-manifolds](https://doi.org/10.1016/S0166-8641(96)00151-4). *Topology Appl.* **78** (1997), 95–122. [arXiv:math/0405498](https://arxiv.org/abs/math/0405498). §5, Figs. 34–38 and Remark 5.11(1).

### Reconstruction of quantum field theories

**[14]** B. Durhuus and T. Jónsson. [Classification and construction of unitary topological field theories in two dimensions](https://doi.org/10.1063/1.530752). *J. Math. Phys.* **35** (1994), 5306–5313. [arXiv:hep-th/9308043](https://arxiv.org/abs/hep-th/9308043). §5.

**[15]** J. McNamara and Z. Wang. [Wormholes as red herrings: reflection positivity and the reconstruction of unitary quantum field theories](https://arxiv.org/pdf/2607.01322). [arXiv:2607.01322](https://arxiv.org/abs/2607.01322) (2026).

**[16]** M. Del Zotto, A. Gadde, and P. Putrov. [From multipartite entanglement to TQFT](https://arxiv.org/pdf/2602.16770). [arXiv:2602.16770](https://arxiv.org/abs/2602.16770) (2026). [§3.1](https://arxiv.org/html/2602.16770v2#S3.SS1).

**[17]** M. Del Zotto, A. Gadde, and P. Putrov. [Multipartite entanglement, TQFT partition functions and PL bordism](https://arxiv.org/pdf/2611.07000). [arXiv:2611.07000](https://arxiv.org/abs/2611.07000) (2026).

**[18]** I. Romaidis and I. Runkel. [CFT correlators and mapping class group averages](https://doi.org/10.1007/s00220-024-05111-6). *Commun. Math. Phys.* **405** (2024), article 247. [arXiv:2309.14000](https://arxiv.org/abs/2309.14000).

### Modular categories and anyon statistics

**[19]** A. Yu. Kitaev. [Fault-tolerant quantum computation by anyons](https://doi.org/10.1016/S0003-4916(02)00018-0). *Ann. Phys.* **303** (2003), 2–30. [arXiv:quant-ph/9707021](https://arxiv.org/abs/quant-ph/9707021).

**[20]** P. Etingof, D. Nikshych, and V. Ostrik. [On fusion categories](https://doi.org/10.4007/annals.2005.162.581). *Ann. of Math. (2)* **162** (2005), 581–642. [arXiv:math/0203060](https://arxiv.org/abs/math/0203060).

**[21]** P. Etingof, D. Nikshych, and V. Ostrik. [Fusion categories and homotopy theory](https://doi.org/10.4171/QT/6). *Quantum Topol.* **1** (2010), 209–273. With an appendix by E. Meir. [arXiv:0909.3140](https://arxiv.org/abs/0909.3140).

**[22]** P. Bruillard, S.-H. Ng, E. C. Rowell, and Z. Wang. [Rank-finiteness for modular categories](https://doi.org/10.1090/jams/842). *J. Amer. Math. Soc.* **29** (2016), 857–881. [arXiv:1310.7050](https://arxiv.org/abs/1310.7050).

**[23]** T. Hagge and M. Titsworth. [Geometric invariants for fusion categories](https://arxiv.org/pdf/1509.03275). [arXiv:1509.03275](https://arxiv.org/abs/1509.03275) (2015).

**[24]** B. Collins and P. Śniady. [Integration with respect to the Haar measure on unitary, orthogonal and symplectic group](https://doi.org/10.1007/s00220-006-1554-3). *Commun. Math. Phys.* **264** (2006), 773–795. [arXiv:math-ph/0402073](https://arxiv.org/abs/math-ph/0402073).

**[25]** M. Mignard and P. Schauenburg. [Modular categories are not determined by their modular data](https://doi.org/10.1007/s11005-021-01395-0). *Lett. Math. Phys.* **111** (2021), article 60. [arXiv:1708.02796](https://arxiv.org/abs/1708.02796).

**[26]** P. Bonderson, C. Delaney, C. Galindo, E. C. Rowell, A. Tran, and Z. Wang. [On invariants of modular categories beyond modular data](https://doi.org/10.1016/j.jpaa.2018.12.017). *J. Pure Appl. Algebra* **223** (2019), 4065–4088. [arXiv:1805.05736](https://arxiv.org/abs/1805.05736).

**[27]** C. Delaney and A. Tran. [A systematic search of knot and link invariants beyond modular data](https://arxiv.org/pdf/1806.02843). [arXiv:1806.02843](https://arxiv.org/abs/1806.02843) (2018).

**[28]** R. Luo and J. Tian. [Inequivalent modular tensor categories with identical $S$, $T$ and $W$](https://arxiv.org/pdf/2609.33231). [arXiv:2609.33231](https://arxiv.org/abs/2609.33231) (2026).

**[29]** T. Nicosanti, P. Putrov, and J. Quenta-Raygada. [Link invariants in nilpotent group gauge theories](https://arxiv.org/pdf/2611.18237). [arXiv:2611.18237](https://arxiv.org/abs/2611.18237) (2026).

### Finite gauge theories and quantum doubles

**[30]** R. Dijkgraaf and E. Witten. [Topological gauge theories and group cohomology](https://doi.org/10.1007/BF02096988). *Commun. Math. Phys.* **129** (1990), 393–429.

**[31]** D. Altschuler and A. Coste. [Quasi-quantum groups, knots, three-manifolds, and topological field theory](https://doi.org/10.1007/BF02096567). *Commun. Math. Phys.* **150** (1992), 83–107. [arXiv:hep-th/9202047](https://arxiv.org/abs/hep-th/9202047).

**[32]** D. S. Freed and F. Quinn. [Chern–Simons theory with finite gauge group](https://doi.org/10.1007/BF02096860). *Commun. Math. Phys.* **156** (1993), 435–472. [arXiv:hep-th/9111004](https://arxiv.org/abs/hep-th/9111004).

**[33]** V. Turaev and A. Virelizier. [On two approaches to 3-dimensional TQFTs](https://arxiv.org/pdf/1006.3501). [arXiv:1006.3501](https://arxiv.org/abs/1006.3501) (2010, revised 2013).

**[34]** N. Sato and M. Wakui. [$(2+1)$-dimensional topological quantum field theory with a Verlinde basis and Turaev–Viro–Ocneanu invariants of 3-manifolds](https://doi.org/10.2140/gtm.2002.4.281). *Geom. Topol. Monogr.* **4** (2002), 281–294. [arXiv:math/0210368](https://arxiv.org/abs/math/0210368).

**[35]** S. Beigi, P. W. Shor, and D. Whalen. [The quantum double model with boundary: condensations and symmetries](https://doi.org/10.1007/s00220-011-1294-x). *Commun. Math. Phys.* **306** (2011), 663–694. [arXiv:1006.5479](https://arxiv.org/abs/1006.5479).

**[36]** A. Davydov. [Modular invariants for group-theoretical modular data. I](https://doi.org/10.1016/j.jalgebra.2009.11.041). *J. Algebra* **323** (2010), 1321–1348. [arXiv:0908.1044](https://arxiv.org/abs/0908.1044).

**[37]** D. Naidu. [Categorical Morita equivalence for group-theoretical categories](https://doi.org/10.1080/00927870701511996). *Commun. Algebra* **35** (2007), 3544–3565. [arXiv:math/0605530](https://arxiv.org/abs/math/0605530).

**[38]** C. Galindo and J. Y. Plavnik. [Tensor functors between Morita duals of fusion categories](https://doi.org/10.1007/s11005-016-0914-y). *Lett. Math. Phys.* **107** (2017), 553–590. [arXiv:1407.2783](https://arxiv.org/abs/1407.2783).

**[39]** K. Shimizu. [Monoidal Morita invariants for finite group algebras](https://doi.org/10.1016/j.jalgebra.2009.08.021). *J. Algebra* **323** (2010), 397–418. [arXiv:0905.1185](https://arxiv.org/abs/0905.1185).

**[40]** A. J. Duncan, G. J. Ellis, and N. D. Gilbert. [A Mayer–Vietoris sequence in group homology and the decomposition of relation modules](https://doi.org/10.1017/S0017089500031062). *Glasgow Math. J.* **37** (1995), 159–171.

**[41]** N. M. Dunfield and W. P. Thurston. [Finite covers of random 3-manifolds](https://doi.org/10.1007/s00222-006-0001-6). *Invent. Math.* **166** (2006), 457–521. [arXiv:math/0502567](https://arxiv.org/abs/math/0502567).

**[42]** J. Maher. [Random Heegaard splittings](https://doi.org/10.1112/jtopol/jtq031). *J. Topol.* **3** (2010), 997–1025. [arXiv:0809.4881](https://arxiv.org/abs/0809.4881).

**[43]** W. Sawin and M. M. Wood. [Finite quotients of 3-manifold groups](https://doi.org/10.1007/s00222-024-01262-4). *Invent. Math.* **237** (2024), 349–440. [arXiv:2203.01140](https://arxiv.org/abs/2203.01140).

### Further reading on reconstruction

**[44]** E. Rowell, R. Stong, and Z. Wang. [On classification of modular tensor categories](https://doi.org/10.1007/s00220-009-0908-z). *Commun. Math. Phys.* **292** (2009), 343–389. [arXiv:0712.1377](https://arxiv.org/abs/0712.1377).

**[45]** P. Bonderson, M. Freedman, and C. Nayak. [Measurement-only topological quantum computation via anyonic interferometry](https://doi.org/10.1016/j.aop.2008.09.009). *Ann. Phys.* **324** (2009), 787–826. [arXiv:0808.1933](https://arxiv.org/abs/0808.1933).

**[46]** P. Teichner. [Slice Knots: Knot Theory in the 4th Dimension](https://people.mpim-bonn.mpg.de/teichner/Math/ewExternalFiles/Lecture-notes-sliceknots.pdf#page=17). Lecture notes (2011), Example 3.5, pp. 17–19.

**[47]** L. Lovász. [The rank of connection matrices and the dimension of graph algebras](https://doi.org/10.1016/j.ejc.2005.04.012). *European J. Combin.* **27** (2006), 962–970. [arXiv:math/0408232](https://arxiv.org/abs/math/0408232).

**[48]** J.-Y. Cai and A. Govorov. [On a theorem of Lovász that $\hom(\cdot,H)$ determines the isomorphism type of $H$](https://doi.org/10.4230/LIPIcs.ITCS.2020.17). *ITCS 2020*, LIPIcs **151** (2020), article 17. [arXiv:1909.03693](https://arxiv.org/abs/1909.03693).

**[49]** P. Selinger. [A survey of graphical languages for monoidal categories](https://doi.org/10.1007/978-3-642-12821-9_4). In *New Structures for Physics*, Lecture Notes in Physics **813**, Springer, 2011, 289–355. [arXiv:0908.3347](https://arxiv.org/abs/0908.3347).

**[50]** T. G. Gerasimova, R. A. Horn, and V. V. Sergeichuk. [Simultaneous unitary equivalences](https://doi.org/10.1016/j.laa.2011.09.031). *Linear Algebra Appl.* **438** (2013), 3829–3835. [arXiv:1112.4446](https://arxiv.org/abs/1112.4446).

**[51]** A. Schrijver. [Tensor subalgebras and first fundamental theorems in invariant theory](https://doi.org/10.1016/j.jalgebra.2007.10.039). *J. Algebra* **319** (2008), 1305–1319. [arXiv:math/0604240](https://arxiv.org/abs/math/0604240).

**[52]** C. Galindo. [On braided and ribbon unitary fusion categories](https://doi.org/10.4153/CMB-2013-017-5). *Canad. Math. Bull.* **57** (2014), 506–510. [arXiv:1209.2022](https://arxiv.org/abs/1209.2022).

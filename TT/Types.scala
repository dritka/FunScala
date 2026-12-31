// Propositions <-> Types
// Proofs <-> Programs

def andDistributesOverOr[P, Q, R]: (P, Either[Q, R]) => Either[(P, Q), (P, R)] =
  (p, qr) => {
    qr match
      case Left(q) => Left((p, q))
      case Right(r) => Right((p, r))
  }

// 1. Commutativity of conjunction
def andCommutes[P, Q]: (P, Q) => (Q, P) = (p, q) => (q, p)

// 2. Commutativity of disjunction
def orCommutes[P, Q]: Either[P, Q] => Either[Q, P] = {
  case Left(p)  => Right(p)
  case Right(q) => Left(q)
}

// 3. Associativity of conjunction
def andAssociates[P, Q, R]: ((P, Q), R) => (P, (Q, R)) =
  (pq, r) => {
    val (p, q) = pq
    (p, (q, r))
  }

// 4. Associativity of disjunction
def orAssociates[P, Q, R]: Either[Either[P, Q], R] => Either[P, Either[Q, R]] =
  case Left(pq) =>
    pq match
      case Left(p)  => Left(p)
      case Right(q) => Right(Left(q))
  case Right(r) => Right(Right(r))

// Implication exercises
// 5. Transitivity of implication
def implicationTransitivity[P, Q, R]: (P => Q, Q => R) => P => R = (imp1, imp2) => p => imp2(imp1(p))

// 6. Implication elimination
def impElim[P, Q]: (P => Q, P) => Q = (imp1, p) => imp1(p)

// 7. Contrapositive
type Not[P] = P => Nothing

// We assume the Law of Excluded Middle as a basic axiom
// thus we throw a NotImplementedError
def LEM[P]: Either[P, Not[P]] = throw new NotImplementedError

/*
* By implication elimination we get Nothing from Not[P] and P
* because Not[P] is defined as the function with the signature
* P => Nothing. Although the function contradiction is expected
* to return a type Q, returning a type of Nothing works because
* in Scala the Nothing type is known as the bottom type, i.e the
* type that is a subtype of every other type
* */
def contradiction[P, Q]: (P, Not[P]) => Q = (p, notP) => notP(p)

def contrapositive[P, Q]: (P => Q) => Not[Q] => Not[P] =
  pimpq => nq => {
    LEM[P] match
      case Left(p) =>
        val q: Q = impElim[P, Q](pimpq, p)
        val np: Not[P] = contradiction[Q, Not[P]](q, nq)
        np
      case Right(np) =>
        np
  }

// Distributivity and absorption
// 8. Distributivity of conjunction over disjunction
def andDistributesOverOrReverse[P, Q, R]: Either[(P, Q), (P, R)] => (P, Either[Q, R]) = {
  case Left(pq)  =>
    val (p, q) = pq
    (p, Left(q))
  case Right(pr) =>
    val (p, r) = pr
    (p, Right(r))
}

// 10. Absorption
def andAbsorption[P, Q]: (P, Either[P, Q]) => P = (p, pq) => p

// More challenging exercises
// 11. Hypothetical syllogism
def hypotheticalSyllogism[P, Q, R]: (P => Q) => (Q => R) => (P => R) =
  pimpq => qimpr => implicationTransitivity(pimpq, qimpr)

// 12. De Morgan's first and second laws
def deMorgan1[P, Q]: Not[Either[P, Q]] => (Not[P], Not[Q]) =
  nporq => {
    def applyContradiction(sym: Either[P, Q]): (Not[P], Not[Q]) =
      contradiction[Either[P, Q], (Not[P], Not[Q])](sym, nporq)

    LEM[P] match
      case Left(p) =>
        val left: Either[P, Q] = Left(p)
        applyContradiction(left)
      case Right(np) =>
        LEM[Q] match
          case Left(q) =>
            val right: Either[P, Q] = Right(q)
            applyContradiction(right)
          case Right(nq) => (np, nq)
  }

// ~P /\ ~Q -> ~(P \/ Q)
def deMorgan1Reverse[P, Q]: (Not[P], Not[Q]) => Not[Either[P, Q]] =
  (np, nq) => {
    LEM[Either[P, Q]] match
      case Left(porq)   =>
        porq match
          case Left(p)  => contradiction[P, Not[Either[P, Q]]](p, np)
          case Right(q) => contradiction[Q, Not[Either[P, Q]]](q, nq)
      case Right(nporq) => nporq
  }

// 13. Double negation law
def doubleNegation[P]: P => Not[Not[P]] =
  p =>
    LEM[Not[P]] match
      case Left(np)   => contradiction[P, Not[Not[P]]](p, np)
      case Right(nnp) => nnp

// 14. Pierce's law (bonus)
def pierce[P, Q]: ((P => Q) => P) => P = ???

// Distributivity of implication over conjunction
def implicationDistributesOverAnd1[P, Q, R]: (P => Q, P => R) => P => (Q, R) =
  (pimpq, pimpr) => p => {
    val q: Q = impElim[P, Q](pimpq, p)
    val r: R = impElim[P, R](pimpr, p)
    (q, r)
  }

def implicationDistributesOverAnd2[P, Q, R]: (P => (Q, R)) => (P => Q, P => R) =
  pimpqr => {
    val f: P => Q = (p: P) => pimpqr(p)._1
    val g: P => R = (p: P) => pimpqr(p)._2
    (f, g)
  }

// Proving tautologies
def exercise2[P, Q, R, S]: (P => Q, R => S) => Either[P, R] => Either[Q, S] =
  (pimpq, rimps) => {
      case Left(p)  => Left(impElim[P, Q](pimpq, p))
      case Right(r) => Right(impElim[R, S](rimps, r))
  }

// (P /\ Q) -> R <-> P -> Q -> R
def currUncurry1[P, Q, R]: ((P, Q) => R) => P => Q => R =
  f => p => q => f(p, q)

def curryUncurry2[P, Q, R]: (P => Q => R) => (P, Q) => R =
  f => (p, q) => f(p)(q)
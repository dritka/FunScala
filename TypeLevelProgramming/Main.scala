package TLM

object Types {
  sealed trait Nat
  class _0 extends Nat
  class Succ[N <: Nat] extends Nat

  type _1 = Succ[_0]
  type _2 = Succ[_1] // Succ[Succ[_0]]
  type _3 = Succ[_2] // Succ[Succ[Succ[_0]]]
  type _4 = Succ[_3]
  type _5 = Succ[_4]
  type _6 = Succ[_5]
  type _7 = Succ[_6]
  type _8 = Succ[_7]
  type _9 = Succ[_8]
  type _10 = Succ[_9]
  type _11 = Succ[_10]
  type _12 = Succ[_11]

  /*
  // _2 < _4
  trait <[A <: Nat, B <: Nat]
  object < {
    implicit def ltBasic[B <: Nat]: <[_0, Succ[B]] = new <[_0, Succ[B]] {}
    implicit def inductive[A <: Nat, B <: Nat](implicit lt: <[A, B]): <[Succ[A], Succ[B]] = new <[Succ[A], Succ[B]] {}
    def apply[A <: Nat, B <: Nat](implicit lt: <[A, B]) = lt
  }
  val comparison: _1 < _3 = <[_1, _3]
  // val comparison: _3 < _1 = <[_3, _1] - compile time error
  */

  trait <=[A <: Nat, B <: Nat]
  object <= {
    implicit def lteBasic[B <: Nat]: <=[_0, B] = new <=[_0, B] {}
    implicit def inductive[A <: Nat, B <: Nat](implicit lte: <=[A, B]): <=[Succ[A], Succ[B]] = new <=[Succ[A], Succ[B]] {}
    def apply[A <: Nat, B <: Nat](implicit lte: <=[A, B]) = lte
  }
  // val invalidLte: _3 <= _1 = <=[_3, _1] - will not compile

  // Equality for natural numbers
  trait ===[A <: Nat, B <: Nat]
  object === {
    implicit def refl[A <: Nat]: ===[A, A] = new ===[A, A] {}
    def apply[A <: Nat, B <: Nat](implicit eq: ===[A, B]) = eq
    /*
    implicit val eqBasic: ===[_0, _0] = new ===[_0, _0] {}
    implicit def inductive[A <: Nat, B <: Nat](implicit eq: ===[A, B]): ===[Succ[A], Succ[B]] =
      new ===[Succ[A], Succ[B]] {}
    def apply[A <: Nat, B <: Nat](implicit eq: ===[A, B]): ===[A, B] = eq
    */
  }

  // ADD NUMBERS as types
  trait +[A <: Nat, B <: Nat] { type Result <: Nat }
  object + {
    type Plus[A <: Nat, B <: Nat, S <: Nat] = +[A, B] { type Result = S }
    // implicit def pBasic[B <: Nat]: +[_0, B, B] = new +[_0, B, B] {}
    implicit val zero: Plus[_0, _0, _0] = new +[_0, _0] { type Result = _0 }
    // for every A <: Nat st A > 0, we have A + 0 = A and 0 + A = A
    implicit def basicRight[A <: Nat](implicit lt: _0 < A): Plus[_0, A, A] = new +[_0, A] { type Result = A }
    implicit def basicLeft[A <: Nat](implicit lt: _0 < A): Plus[A, _0, A] = new +[A, _0] { type Result = A }

    // if A + B = S, then Succ[A] + Succ[B] = Succ[Succ[S]]
    implicit def inductive[A <: Nat, B <: Nat, S <: Nat](implicit plus: Plus[A, B, S]): Plus[Succ[A], Succ[B], Succ[Succ[S]]] =
      new +[Succ[A], Succ[B]] { type Result = Succ[Succ[S]] }

    def apply[A <: Nat, B <: Nat](implicit plus: +[A, B]): Plus[A, B, plus.Result] = plus
  }

  // Heterogeneous List
  sealed trait HList
  class HNil extends HList
  class ::[H <: Nat, T <: HList] extends HList

  trait Eq[L <: HList, R <: HList]
  object Eq {
    implicit val basic: Eq[HNil, HNil] = new Eq[HNil, HNil] {}
    implicit def inductive[N1 <: Nat, N2 <: Nat, A <: HList, B <: HList](implicit lEquality: Eq[A, B], natEquality: ===[N1, N2]): Eq[N1 :: A, N2 :: B] =
      new Eq[N1 :: A, N2 :: B] {}
    def apply[A <: HList, B <: HList](implicit equality: Eq[A, B]): Eq[A, B] = equality
  }
  val eqTest2: Eq[_1 :: _2 :: _3 :: HNil, _1 :: _2 :: _3 :: HNil] = Eq.apply

  trait Split[HL <: HList, L <: HList, R <: HList]
  object Split {
    implicit val basic: Split[HNil, HNil, HNil] = new Split[HNil, HNil, HNil] {}
    implicit def basic2[N <: Nat]: Split[N :: HNil, N :: HNil, HNil] = new Split[N :: HNil, N :: HNil, HNil] {}
    implicit def inductive[N1 <: Nat, N2 <: Nat, T <: HList, L <: HList, R <: HList](implicit split: Split[T, L, R]): Split[N1 :: N2 :: T, N1 :: L, N2 :: R] =
      new Split[N1 :: N2 :: T, N1 :: L, N2 :: R] {}

    def apply[HL <: HList, L <: HList, R <: HList](implicit split: Split[HL, L, R]) = split
  }

  trait Merge[LA <: HList, LB <: HList, L <: HList]
  object Merge {
    implicit def basicLeft[L <: HList]: Merge[HNil, L, L] = new Merge[HNil, L, L] {}
    implicit def basicRight[L <: HList]: Merge[L, HNil, L] = new Merge[L, HNil, L] {}

    implicit def inductiveLTE[N1 <: Nat, T1 <: HList, N2 <: Nat, T2 <: HList, TR <: HList](implicit merge: Merge[T1, N2 :: T2, TR], lte: <=[N1, N2]): Merge[N1 :: T1, N2 :: T2, N1 :: TR] =
      new Merge[N1 :: T1, N2 :: T2, N1 :: TR] {}

    implicit def inductiveGT[N1 <: Nat, T1 <: HList, N2 <: Nat, T2 <: HList, TR <: HList](implicit merge: Merge[N1 :: T1, T2, TR], lte: <[N2, N1]): Merge[N1 :: T1, N2 :: T2, N2 :: TR] =
      new Merge[N1 :: T1, N2 :: T2, N2 :: TR] {}

    def apply[LA <: HList, LB <: HList, L <: HList](implicit merge: Merge[LA, LB, L]) = merge
  }

  trait Sort[L <: HList] { type Result <: HList }
  object Sort {
    type SortOp[L <: HList, O <: HList] = Sort[L] { type Result = O }
    implicit val basicNil: SortOp[HNil, HNil] = new Sort[HNil] { type Result = HNil }
    implicit def basicOne[N <: Nat]: SortOp[N :: HNil, N :: HNil] = new Sort[N :: HNil] { type Result = N :: HNil }
    implicit def inductive[I <: HList, L <: HList, R <: HList, SL <: HList, SR <: HList, O <: HList](implicit split: Split[I, L, R], sortLeft: SortOp[L, SL], sortRight: SortOp[R, SR], merge: Merge[SL, SR, O]): SortOp[I, O] =
      new Sort[I] { type Result = O }

    def apply[L <: HList](implicit sort: Sort[L]): SortOp[L, sort.Result] = sort
  }

  trait <[A <: Nat, B <: Nat]
  given ltBasic[A <: Nat]: <[_0, Succ[A]] with {}
  given ltInductive[A <: Nat, B <: Nat](using lt: <[A, B]): <[Succ[A], Succ[B]] with {}

  trait >[A <: Nat, B <: Nat]
  given gtInductive[A <: Nat, B <: Nat](using lt: <[A, B]): >[B, A] with {}

  trait OpenInterval[A <: Nat, B <: Nat, C <: Nat]
  given oiBasic[A <: Nat, B <: Nat](using lt1: <[_0, A], lt2: <[A, B]): OpenInterval[_0, A, B] with {}
  given oiInductive[A <: Nat, B <: Nat, C <: Nat](using oi: OpenInterval[A, B, C]): OpenInterval[Succ[A], Succ[B], Succ[C]] with {}

  // BST (Binary Search Trees) -- definition
  sealed trait NatTree
  class NilNode extends NatTree
  class NatNode[N <: Nat, L <: NatTree, R <: NatTree] extends NatTree

  /*
  // define if two BSTs are equal
  trait NTEq[F <: NatTree, S <: NatTree]
  object NTEq {
    implicit val basic: NTEq[NilNode, NilNode] = new NTEq[NilNode, NilNode] {}
    implicit def inductive[N1 <: Nat, N2 <: Nat, LT1 <: NatTree, LT2 <: NatTree, RT1 <: NatTree, RT2 <: NatTree](implicit nteql: NTEq[LT1, LT2], nteqr: NTEq[RT1, RT2], natEq: ===[N1, N2]): NTEq[NatNode[N1, LT1, RT1], NatNode[N2, LT2, RT2]] =
      new NTEq[NatNode[N1, LT1, RT1], NatNode[N2, LT2, RT2]] {}

    def apply[F <: NatTree, S <: NatTree](implicit eq: NTEq[F, S]) = eq
  }

  type first = NatNode[_0, NatNode[_4, NilNode, NilNode], NatNode[_2, NilNode, NilNode]]
  type second = NatNode[_0, NatNode[_1, NilNode, NilNode], NatNode[_2, NilNode, NilNode]]
  // val nteqTest: NTEq[first, second] = NTEq.apply -- won't compile
  */

  trait TLt[N <: Nat, T <: NatTree]
  object TLt {
    implicit def ltTreeBasic[N <: Nat]: TLt[N, NilNode] = new TLt[N, NilNode] {}
    implicit def ltTreeBasic1[N <: Nat, H <: Nat](implicit natGt: <[H, N]): TLt[N, NatNode[H, NilNode, NilNode]] = new TLt[N, NatNode[H, NilNode, NilNode]] {}
    implicit def ltTreeInductive[N <: Nat, H <: Nat, LT <: NatTree, RT <: NatTree](implicit ltb: TLt[N, RT], natGt: <[H, N]): TLt[N, NatNode[H, LT, RT]] =
      new TLt[N, NatNode[H, LT, RT]] {}

    def apply[N <: Nat, T <: NatTree](implicit tlt: TLt[N, T]) = tlt
  }

  trait TGt[N <: Nat, T <: NatTree]
  object TGt {
    implicit def gtTreeBasic[N <: Nat]: TGt[N, NilNode] = new TGt[N, NilNode] {}
    implicit def gtTreeBasic1[N <: Nat, H <: Nat](implicit natLt: <[N, H]): TGt[N, NatNode[H, NilNode, NilNode]] = new TGt[N, NatNode[H, NilNode, NilNode]] {}
    implicit def gtTreeInductive[N <: Nat, H <: Nat, LT <: NatTree, RT <: NatTree](implicit rts: TGt[N, LT], natLt: <[N, H]): TGt[N, NatNode[H, LT, RT]] =
      new TGt[N, NatNode[H, LT, RT]] {}

    def apply[N <: Nat, T <: NatTree](implicit tgt: TGt[N, T]) = tgt
  }

  trait BST[T <: NatTree]
  object BST {
    implicit val basic: BST[NilNode] = new BST[NilNode] {}
    implicit def basic2[A <: Nat]: BST[NatNode[A, NilNode, NilNode]] = new BST[NatNode[A, NilNode, NilNode]] {}
    implicit def inductive[N1 <: Nat, N2 <: Nat, N3 <: Nat, LT1 <: NatTree, LT2 <: NatTree, RT1 <: NatTree, RT2 <: NatTree](implicit leftBST1: BST[LT1], leftBST2: BST[LT2], rightBST1: BST[RT1], rightBST2: BST[RT2], rts: TLt[N1, RT1], ltb: TGt[N1, LT2], gt: <[N2, N1], lt: <[N1, N3]): BST[NatNode[N1, NatNode[N2, LT1, RT1], NatNode[N3, LT2, RT2]]] =
      new BST[NatNode[N1, NatNode[N2, LT1, RT1], NatNode[N3, LT2, RT2]]] {}

    def apply[T <: NatTree](implicit bst: BST[T]) = bst
  }

  val bst1: BST[
    NatNode[
      _12,
      NatNode[_5, NatNode[_6, NilNode, NilNode], NatNode[_4, NilNode, NilNode]],
      NatNode[_11, NatNode[_10, NilNode, NilNode], NilNode]
    ]
  ] = BST.apply
  
  val bst2: BST[
    NatNode[
      _7,
      NatNode[_5, NatNode[_6, NilNode, NilNode], NatNode[_4, NilNode, NilNode]],
      NatNode[_11, NatNode[_10, NilNode, NilNode], NilNode]
    ]
  ] = BST.apply
}

@main def main(): Unit = ???

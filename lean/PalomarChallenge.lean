module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander S. Donahue
-- Standalone zero-import Palomar Challenge Contract for promislow-fracton-amoeba.
@[expose] public section
namespace PromislowFracton
class SimpleCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
namespace SimpleCommRing
variable {R : Type} [SimpleCommRing R]
def sub (a b : R) : R := add a (neg b)
def ofNat (n : Nat) : R :=
  match n with
  | 0 => zero
  | k + 1 => add (ofNat k) one
def npow (a : R) : Nat → R
  | 0 => one
  | k + 1 => mul a (npow a k)
end SimpleCommRing
class SimpleIntegralDomain (R : Type) extends SimpleCommRing R where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero
class SimpleField (K : Type) extends SimpleIntegralDomain K where
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
instance instSimpleCommRingInt : SimpleCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
instance instSimpleCommRingF2 : SimpleCommRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
inductive F4 where
  | zero : F4
  | one : F4
  | w : F4
  | w2 : F4
  deriving DecidableEq, Repr
namespace F4
def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | w, w => zero
  | w2, w2 => zero
  | one, w => w2
  | w, one => w2
  | one, w2 => w
  | w2, one => w
  | w, w2 => one
  | w2, w => one
def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | w, w => w2
  | w2, w2 => w
  | w, w2 => one
  | w2, w => one
def inv : F4 → F4
  | zero => zero
  | one => one
  | w => w2
  | w2 => w
instance instSimpleCommRingF4 : SimpleCommRing F4 where
  zero := F4.zero
  one := F4.one
  add := F4.add
  neg := id
  mul := F4.mul
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
end F4
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr
namespace RatQ
def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩
def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def half : RatQ := ⟨1, 2, by decide⟩
def quarter : RatQ := ⟨1, 4, by decide⟩
def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)
end RatQ
inductive Coset where
  | e  : Coset   -- 1
  | a  : Coset   -- a
  | b  : Coset   -- b
  | ab : Coset   -- ab
  deriving DecidableEq, Repr, Ord
namespace Coset
def toNat : Coset → Nat
  | e  => 0
  | a  => 1
  | b  => 2
  | ab => 3
def signX : Coset → Int
  | e => 1 | a => 1 | b => -1 | ab => -1
def signY : Coset → Int
  | e => 1 | a => -1 | b => 1 | ab => -1
def signZ : Coset → Int
  | e => 1 | a => -1 | b => -1 | ab => 1
def mulCocycle : Coset → Coset → (Int × Int × Int × Coset)
  | e,  c  => (0, 0, 0, c)
  | c,  e  => (0, 0, 0, c)
  | a,  a  => (1, 0, 0, e)
  | a,  b  => (0, 0, 0, ab)
  | a,  ab => (1, 0, 0, b)
  | b,  a  => (-1, 1, -1, ab)
  | b,  b  => (0, 1, 0, e)
  | b,  ab => (-1, 0, -1, a)
  | ab, a  => (0, -1, 1, b)
  | ab, b  => (0, -1, 0, a)
  | ab, ab => (0, 0, 1, e)
end Coset
structure ElemP where
  ix : Int
  iy : Int
  iz : Int
  c  : Coset
  deriving DecidableEq, Repr
namespace ElemP
def one : ElemP := ⟨0, 0, 0, Coset.e⟩
def genA : ElemP := ⟨0, 0, 0, Coset.a⟩
def genB : ElemP := ⟨0, 0, 0, Coset.b⟩
def genAB : ElemP := ⟨0, 0, 0, Coset.ab⟩
def genX : ElemP := ⟨1, 0, 0, Coset.e⟩
def genY : ElemP := ⟨0, 1, 0, Coset.e⟩
def genZ : ElemP := ⟨0, 0, 1, Coset.e⟩
def mul (g₁ g₂ : ElemP) : ElemP :=
  let (dx, dy, dz, c3) := Coset.mulCocycle g₁.c g₂.c
  ⟨g₁.ix + Coset.signX g₁.c * g₂.ix + dx,
   g₁.iy + Coset.signY g₁.c * g₂.iy + dy,
   g₁.iz + Coset.signZ g₁.c * g₂.iz + dz,
   c3⟩
def inv (g : ElemP) : ElemP :=
  let (dx, dy, dz, _) := Coset.mulCocycle g.c g.c
  ⟨-dx - Coset.signX g.c * g.ix,
   -dy - Coset.signY g.c * g.iy,
   -dz - Coset.signZ g.c * g.iz,
   g.c⟩
def pow (g : ElemP) (n : Nat) : ElemP :=
  Nat.rec one (fun _ ih => mul g ih) n
def cmp (g₁ g₂ : ElemP) : Ordering :=
  match compare g₁.c.toNat g₂.c.toNat with
  | .eq =>
    match compare g₁.ix g₂.ix with
    | .eq =>
      match compare g₁.iy g₂.iy with
      | .eq => compare g₁.iz g₂.iz
      | o => o
    | o => o
  | o => o
end ElemP
def v4Act (c : Coset) (pt : Int × Int × Int) : Int × Int × Int :=
  (Coset.signX c * pt.1, Coset.signY c * pt.2.1, Coset.signZ c * pt.2.2)
structure TorusPt (R : Type) [SimpleCommRing R] where
  x  : R
  xi : R
  y  : R
  yi : R
  z  : R
  zi : R
  hx : SimpleCommRing.mul x xi = SimpleCommRing.one
  hy : SimpleCommRing.mul y yi = SimpleCommRing.one
  hz : SimpleCommRing.mul z zi = SimpleCommRing.one
namespace TorusPt
variable {R : Type} [SimpleCommRing R]
def zpow (a ai : R) (k : Int) : R :=
  match k with
  | Int.ofNat n => SimpleCommRing.npow a n
  | Int.negSucc n => SimpleCommRing.npow ai (n + 1)
def mon (pt : TorusPt R) (i j k : Int) : R :=
  SimpleCommRing.mul (SimpleCommRing.mul (zpow pt.x pt.xi i) (zpow pt.y pt.yi j)) (zpow pt.z pt.zi k)
def v4 (c : Coset) (pt : TorusPt R) : TorusPt R :=
  Coset.casesOn (motive := fun _ => TorusPt R) c
    pt
    ⟨pt.x, pt.xi, pt.yi, pt.y, pt.zi, pt.z,
     pt.hx, SimpleCommRing.mul_comm pt.y pt.yi ▸ pt.hy,
     SimpleCommRing.mul_comm pt.z pt.zi ▸ pt.hz⟩
    ⟨pt.xi, pt.x, pt.y, pt.yi, pt.zi, pt.z,
     SimpleCommRing.mul_comm pt.x pt.xi ▸ pt.hx, pt.hy,
     SimpleCommRing.mul_comm pt.z pt.zi ▸ pt.hz⟩
    ⟨pt.xi, pt.x, pt.yi, pt.y, pt.z, pt.zi,
     SimpleCommRing.mul_comm pt.x pt.xi ▸ pt.hx,
     SimpleCommRing.mul_comm pt.y pt.yi ▸ pt.hy, pt.hz⟩
end TorusPt
abbrev Mat4 (R : Type) := Coset → Coset → R
namespace Mat4
variable {R : Type} [SimpleCommRing R]
def zero : Mat4 R := fun _ _ => SimpleCommRing.zero
def one : Mat4 R := fun i j => if i = j then SimpleCommRing.one else SimpleCommRing.zero
def add (A B : Mat4 R) : Mat4 R := fun i j => SimpleCommRing.add (A i j) (B i j)
def shift (A : Mat4 R) (E : R) : Mat4 R :=
  fun i j => if i = j then SimpleCommRing.sub (A i j) E else A i j
def mul (A B : Mat4 R) : Mat4 R := fun i j =>
  SimpleCommRing.add
    (SimpleCommRing.add (SimpleCommRing.mul (A i Coset.e) (B Coset.e j))
                        (SimpleCommRing.mul (A i Coset.a) (B Coset.a j)))
    (SimpleCommRing.add (SimpleCommRing.mul (A i Coset.b) (B Coset.b j))
                        (SimpleCommRing.mul (A i Coset.ab) (B Coset.ab j)))
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  let m := SimpleCommRing.mul; let a := SimpleCommRing.add; let s := SimpleCommRing.sub
  a (s (m a00 (s (m a11 a22) (m a12 a21)))
       (m a01 (s (m a10 a22) (m a12 a20))))
    (m a02 (s (m a10 a21) (m a11 a20)))
def det4 (M : Mat4 R) : R :=
  let m := SimpleCommRing.mul; let s := SimpleCommRing.sub; let a := SimpleCommRing.add
  let c0 := det3 (M .a .a) (M .a .b) (M .a .ab) (M .b .a) (M .b .b) (M .b .ab) (M .ab .a) (M .ab .b) (M .ab .ab)
  let c1 := det3 (M .a .e) (M .a .b) (M .a .ab) (M .b .e) (M .b .b) (M .b .ab) (M .ab .e) (M .ab .b) (M .ab .ab)
  let c2 := det3 (M .a .e) (M .a .a) (M .a .ab) (M .b .e) (M .b .a) (M .b .ab) (M .ab .e) (M .ab .a) (M .ab .ab)
  let c3 := det3 (M .a .e) (M .a .a) (M .a .b) (M .b .e) (M .b .a) (M .b .b) (M .ab .e) (M .ab .a) (M .ab .b)
  s (a (s (m (M .e .e) c0) (m (M .e .a) c1)) (m (M .e .b) c2)) (m (M .e .ab) c3)
end Mat4
abbrev GroupRingElem (R : Type) := List (ElemP × R)
namespace GroupRingElem
variable {R : Type} [SimpleCommRing R]
def one : GroupRingElem R := [(ElemP.one, SimpleCommRing.one)]
def add (u v : GroupRingElem R) : GroupRingElem R := u ++ v
def mul (u v : GroupRingElem R) : GroupRingElem R :=
  u.flatMap (fun (g1, c1) => v.map (fun (g2, c2) => (ElemP.mul g1 g2, SimpleCommRing.mul c1 c2)))
def coeff (u : GroupRingElem R) (g : ElemP) : R :=
  u.foldl (fun acc (h, c) => if h = g then SimpleCommRing.add acc c else acc) SimpleCommRing.zero
def blochSingle (g : ElemP) (c : R) (pt : TorusPt R) : Mat4 R :=
  fun row col =>
    let mc := Coset.mulCocycle row g.c
    if col = mc.2.2.2 then
      SimpleCommRing.mul c
        (TorusPt.mon pt
          (Coset.signX row * g.ix + mc.1)
          (Coset.signY row * g.iy + mc.2.1)
          (Coset.signZ row * g.iz + mc.2.2.1))
    else
      SimpleCommRing.zero
def blochEval (u : GroupRingElem R) (pt : TorusPt R) : Mat4 R :=
  u.foldl (fun acc (g, c) => Mat4.add acc (blochSingle g c pt)) Mat4.zero
def psiFormal (u : GroupRingElem R) (row col : Coset) (pt : Int × Int × Int) : R :=
  u.foldl (fun acc gc =>
    let mc := Coset.mulCocycle row gc.1.c
    if col = mc.2.2.2 ∧ pt = (Coset.signX row * gc.1.ix + mc.1, Coset.signY row * gc.1.iy + mc.2.1, Coset.signZ row * gc.1.iz + mc.2.2.1)
    then SimpleCommRing.add acc gc.2
    else acc) SimpleCommRing.zero
end GroupRingElem
def blochAtSign (P Q R_ S sx sy sz : Int) : Mat4 Int :=
  fun row col =>
    let spow (s : Int) (e : Int) : Int := if e % 2 = 0 then 1 else s
    let term (c : Coset) (v : Int) : Int :=
      let mc := Coset.mulCocycle row c
      if col = mc.2.2.2 then v * spow sx mc.1 * spow sy mc.2.1 * spow sz mc.2.2.1 else 0
    term .e P + term .a Q + term .b R_ + term .ab S
def cmp3 (a b : Int × Int × Int) : Ordering :=
  Ordering.casesOn (motive := fun _ => Ordering) (compare a.1 b.1)
    .lt
    (Ordering.casesOn (motive := fun _ => Ordering) (compare a.2.1 b.2.1)
      .lt
      (compare a.2.2 b.2.2)
      .gt)
    .gt
def spInsert {K : Type} (cmp : K → K → Ordering) (k : K) (v : Int) :
    List (K × Int) → List (K × Int)
  | [] => if v = 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    match cmp k k' with
    | .lt => if v = 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest
    | .eq => let s := v + v'; if s = 0 then rest else (k', s) :: rest
    | .gt => (k', v') :: spInsert cmp k v rest
def spCanon {K : Type} (cmp : K → K → Ordering) (l : List (K × Int)) : List (K × Int) :=
  l.foldl (fun acc (k, v) => spInsert cmp k v acc) []
def spMod {K : Type} (m : Int) (a : List (K × Int)) : List (K × Int) :=
  a.filterMap (fun (k, v) => let r := v % m; if r = 0 then none else some (k, r))
def spMergeAux {K : Type} (cmp : K → K → Ordering) :
    Nat → List (K × Int) → List (K × Int) → List (K × Int)
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, (k1, v1) :: xs, (k2, v2) :: ys =>
    match cmp k1 k2 with
    | .lt => (k1, v1) :: spMergeAux cmp fuel xs ((k2, v2) :: ys)
    | .gt => (k2, v2) :: spMergeAux cmp fuel ((k1, v1) :: xs) ys
    | .eq =>
      let s := v1 + v2
      if s = 0 then spMergeAux cmp fuel xs ys else (k1, s) :: spMergeAux cmp fuel xs ys
def spMerge {K : Type} (cmp : K → K → Ordering) (xs ys : List (K × Int)) : List (K × Int) :=
  spMergeAux cmp (xs.length + ys.length) xs ys
def spMergePairs {K : Type} (cmp : K → K → Ordering) :
    List (List (K × Int)) → List (List (K × Int))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => spMerge cmp x y :: spMergePairs cmp rest
def spMergeAll {K : Type} (cmp : K → K → Ordering) :
    Nat → List (List (K × Int)) → List (K × Int)
  | _, [] => []
  | _, [x] => x
  | 0, xs => xs.foldl (spMerge cmp) []
  | fuel + 1, xs => spMergeAll cmp fuel (spMergePairs cmp xs)
def spSort {K : Type} (cmp : K → K → Ordering) (l : List (K × Int)) : List (K × Int) :=
  spMergeAll cmp 20 (l.filterMap fun (k, v) => if v = 0 then none else some [(k, v)])
abbrev ZPElem := List (ElemP × Int)
def zpOne : ZPElem := [(ElemP.one, 1)]
def zpMul (a b : ZPElem) : ZPElem :=
  a.foldl (fun acc (g1, v1) =>
    b.foldl (fun acc2 (g2, v2) => spInsert ElemP.cmp (ElemP.mul g1 g2) (v1 * v2) acc2) acc) []
def zpMulFast (a b : ZPElem) : ZPElem :=
  spSort ElemP.cmp (a.flatMap fun (g1, v1) => b.map fun (g2, v2) => (ElemP.mul g1 g2, v1 * v2))
def zpMulMod (m : Int) (a b : ZPElem) : ZPElem := spMod m (zpMul a b)
def zpMulFastMod (m : Int) (a b : ZPElem) : ZPElem := spMod m (zpMulFast a b)
def zpStar (a : ZPElem) : ZPElem :=
  spSort ElemP.cmp (a.map (fun (g, v) => (ElemP.inv g, v)))
def zpAdd (a b : ZPElem) : ZPElem := spMerge ElemP.cmp a b
def zpSub (a b : ZPElem) : ZPElem := spMerge ElemP.cmp a (b.map fun (k, v) => (k, -v))
abbrev LPoly3 := List ((Int × Int × Int) × Int)
def lpOne : LPoly3 := [((0, 0, 0), 1)]
def lpAdd (a b : LPoly3) : LPoly3 := spMerge cmp3 a b
def lpSub (a b : LPoly3) : LPoly3 := spMerge cmp3 a (b.map fun (k, v) => (k, -v))
def lpMul (a b : LPoly3) : LPoly3 :=
  spMergeAll cmp3 16 (a.map fun (p1, v1) =>
    b.filterMap fun (p2, v2) =>
      let w := v1 * v2
      if w = 0 then none else some ((p1.1 + p2.1, p1.2.1 + p2.2.1, p1.2.2 + p2.2.2), w))
def zpBlochMat (u : ZPElem) (row col : Coset) : LPoly3 :=
  u.foldl (fun acc gv =>
    let mc := Coset.mulCocycle row gv.1.c
    if col = mc.2.2.2 then
      spInsert cmp3 (Coset.signX row * gv.1.ix + mc.1, Coset.signY row * gv.1.iy + mc.2.1, Coset.signZ row * gv.1.iz + mc.2.2.1) gv.2 acc
    else acc) []
def lpDet3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : LPoly3) : LPoly3 :=
  lpAdd
    (lpSub (lpMul a00 (lpSub (lpMul a11 a22) (lpMul a12 a21)))
           (lpMul a01 (lpSub (lpMul a10 a22) (lpMul a12 a20))))
    (lpMul a02 (lpSub (lpMul a10 a21) (lpMul a11 a20)))
def lpDet4 (M : Coset → Coset → LPoly3) : LPoly3 :=
  let c0 := lpDet3 (M .a .a) (M .a .b) (M .a .ab)
                   (M .b .a) (M .b .b) (M .b .ab)
                   (M .ab .a) (M .ab .b) (M .ab .ab)
  let c1 := lpDet3 (M .a .e) (M .a .b) (M .a .ab)
                   (M .b .e) (M .b .b) (M .b .ab)
                   (M .ab .e) (M .ab .b) (M .ab .ab)
  let c2 := lpDet3 (M .a .e) (M .a .a) (M .a .ab)
                   (M .b .e) (M .b .a) (M .b .ab)
                   (M .ab .e) (M .ab .a) (M .ab .ab)
  let c3 := lpDet3 (M .a .e) (M .a .a) (M .a .b)
                   (M .b .e) (M .b .a) (M .b .b)
                   (M .ab .e) (M .ab .a) (M .ab .b)
  lpSub (lpAdd (lpSub (lpMul (M .e .e) c0) (lpMul (M .e .a) c1)) (lpMul (M .e .b) c2))
        (lpMul (M .e .ab) c3)
def lpLookup (p : LPoly3) (pt : Int × Int × Int) : Int :=
  match p.find? (fun (k, _) => k == pt) with
  | some (_, v) => v
  | none => 0
def lpSumCoeffs (p : LPoly3) : Int :=
  p.foldl (fun acc (_, v) => acc + v) 0
def lpIsV4Invariant (p : LPoly3) : Bool :=
  p.all (fun (pt, v) =>
    lpLookup p (v4Act .a pt) == v &&
    lpLookup p (v4Act .b pt) == v &&
    lpLookup p (v4Act .ab pt) == v)
def gardamAlpha : ZPElem :=
  spCanon ElemP.cmp [
    (⟨0, 0, 0, .e⟩, 1), (⟨1, 0, 0, .e⟩, 1), (⟨0, 1, 0, .e⟩, 1), (⟨1, 1, 0, .e⟩, 1),
    (⟨0, 0, -1, .e⟩, 1), (⟨1, 0, -1, .e⟩, 1), (⟨0, 1, -1, .e⟩, 1), (⟨1, 1, -1, .e⟩, 1),
    (⟨-1, -1, 0, .a⟩, 1), (⟨1, 0, 0, .a⟩, 1), (⟨0, -1, 1, .a⟩, 1), (⟨0, 0, 1, .a⟩, 1),
    (⟨0, 0, 0, .b⟩, 1), (⟨1, 0, 0, .b⟩, 1), (⟨0, -1, 1, .b⟩, 1), (⟨1, 1, 1, .b⟩, 1),
    (⟨0, 0, 0, .ab⟩, 1), (⟨1, 0, -1, .ab⟩, 1), (⟨-1, 0, -1, .ab⟩, 1),
    (⟨0, 1, -1, .ab⟩, 1), (⟨0, -1, -1, .ab⟩, 1)
  ]
def gardamBeta : ZPElem :=
  spCanon ElemP.cmp [
    (⟨-1, -1, 0, .e⟩, 1), (⟨-1, -1, 1, .e⟩, 1), (⟨-1, 0, 0, .e⟩, 1), (⟨-1, 0, 1, .e⟩, 1),
    (⟨0, -1, 0, .e⟩, 1), (⟨0, -1, 1, .e⟩, 1), (⟨0, 0, 0, .e⟩, 1), (⟨0, 0, 1, .e⟩, 1),
    (⟨-2, -1, 0, .a⟩, 1), (⟨-1, -1, 1, .a⟩, 1), (⟨-1, 0, 1, .a⟩, 1), (⟨0, 0, 0, .a⟩, 1),
    (⟨0, -2, 1, .b⟩, 1), (⟨0, -1, 0, .b⟩, 1), (⟨1, -1, 0, .b⟩, 1), (⟨1, 0, 1, .b⟩, 1),
    (⟨-1, 0, 0, .ab⟩, 1), (⟨0, -1, 0, .ab⟩, 1), (⟨0, 0, -1, .ab⟩, 1),
    (⟨0, 1, 0, .ab⟩, 1), (⟨1, 0, 0, .ab⟩, 1)
  ]
def IsSign (z : Int) : Prop := z = 1 ∨ z = -1
def evalQSign (q0 q1 q2 q3 sx sy sz : Int) : Int :=
  q0 * (sx * sy) + q1 * sx + q2 * (sy * sz) + q3 * sz
def evalRSign (r0 r1 r2 r3 sx sy sz : Int) : Int :=
  r0 + r1 * sx + r2 * (sy * sz) + r3 * (sx * sy * sz)
def evalSSign (s0 s1 s2 s3 s4 sx sy sz : Int) : Int :=
  s0 + (s1 + s2) * (sx * sz) + (s3 + s4) * (sy * sz)
def evalPSign (p0 p1 p2 p3 p4 p5 p6 p7 sx sy sz : Int) : Int :=
  p0 + p1 * sx + p2 * sy + p3 * (sx * sy) +
  p4 * sz + p5 * (sx * sz) + p6 * (sy * sz) + p7 * (sx * sy * sz)
def linCA {R : Type} [SimpleCommRing R] (u : GroupRingElem R) (cfg : ElemP → R) : ElemP → R :=
  fun g => u.foldl (fun acc hc => SimpleCommRing.add acc (SimpleCommRing.mul hc.2 (cfg (ElemP.mul g hc.1))))
    SimpleCommRing.zero
def leftShift {R : Type} (k : ElemP) (cfg : ElemP → R) : ElemP → R :=
  fun g => cfg (ElemP.mul k g)
def zpToBoolElem (u : ZPElem) : GroupRingElem Bool :=
  u.filterMap (fun (g, v) => if v % 2 = 0 then none else some (g, true))
def signedHaahConicDet (a1 a2 a3 b1 b2 b3 : Int) : Int :=
  let A := -a1 * b3
  let B := a3 * b1 - a2 * b3 - a1 * b2
  let C := -a2 * b2
  let D := -b3
  let E := -b2
  let F := a3
  2 * A * (4 * C * F - E * E) - B * (2 * B * F - D * E) + D * (B * E - 2 * C * D)
def all64Signs : List (Int × Int × Int × Int × Int × Int) :=
  let s : List Int := [1, -1]
  s.flatMap fun a1 => s.flatMap fun a2 => s.flatMap fun a3 =>
  s.flatMap fun b1 => s.flatMap fun b2 => s.map fun b3 =>
    (a1, a2, a3, b1, b2, b3)
def countWithDet (target : Int) : Nat :=
  (all64Signs.filter (fun (a1, a2, a3, b1, b2, b3) => signedHaahConicDet a1 a2 a3 b1 b2 b3 == target)).length
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def cc1D  {R : Type} [SimpleCommRing R] (t : R) : R :=
  let a := SimpleCommRing.add; let m := SimpleCommRing.mul; let o := SimpleCommRing.one
  a (a o t) (m t t)
def cc1Px {R : Type} [SimpleCommRing R] (t : R) : R :=
  let a := SimpleCommRing.add; let m := SimpleCommRing.mul; let n := SimpleCommRing.neg
  let o := SimpleCommRing.one; let three := SimpleCommRing.ofNat 3
  n (a (a o (m three t)) (m t t))
def cc1Py {R : Type} [SimpleCommRing R] (t : R) : R :=
  let a := SimpleCommRing.add; let m := SimpleCommRing.mul; let s := SimpleCommRing.sub
  let o := SimpleCommRing.one
  s (a o t) (m t t)
def cc1Pz {R : Type} [SimpleCommRing R] (t : R) : R :=
  let a := SimpleCommRing.add; let m := SimpleCommRing.mul; let n := SimpleCommRing.neg
  let o := SimpleCommRing.one
  a (a (n o) t) (m t t)
def posPart (z : Int) : Nat := if 0 ≤ z then z.toNat else 0
def negPart (z : Int) : Nat := if z < 0 then (-z).toNat else 0
def modPow (base exp p : Nat) : Nat :=
  Nat.rec (1 % p) (fun _ ih => (base * ih) % p) exp
def hasOddOrderRootFp (p : Nat) : Bool :=
  let oddPart :=
    let rec strip2 : Nat → Nat → Nat
      | 0, n => n
      | fuel + 1, n => if n % 2 = 0 && n > 0 then strip2 fuel (n / 2) else n
    strip2 16 (p - 1)
  (List.range p).any fun x =>
    x > 0 && (List.range p).any fun y =>
      y > 0 &&
      let z := (p - (1 + x + y) % p) % p
      z > 0 &&
      (1 + x * y + y * z + z * x) % p == 0 &&
      modPow x oddPart p == 1 &&
      modPow y oddPart p == 1 &&
      modPow z oddPart p == 1
def haahF_P : ZPElem :=
  spCanon ElemP.cmp [(⟨0,0,0,.e⟩, 1), (⟨1,0,0,.e⟩, 1), (⟨0,1,0,.e⟩, 1), (⟨0,0,1,.e⟩, 1)]
def haahG_P : ZPElem :=
  spCanon ElemP.cmp [(⟨0,0,0,.e⟩, 1), (⟨1,1,0,.e⟩, 1), (⟨0,1,1,.e⟩, 1), (⟨1,0,1,.e⟩, 1)]
def hwIntrinsicF : ZPElem :=
  spCanon ElemP.cmp [(⟨0,0,0,.e⟩, 1), (⟨0,0,0,.a⟩, 1), (⟨0,0,0,.b⟩, 1), (⟨0,0,0,.ab⟩, 1)]
def hwIntrinsicG : ZPElem :=
  spCanon ElemP.cmp [
    (⟨0,0,0,.e⟩, 1), (⟨1,0,0,.e⟩, 1), (⟨-1,0,0,.e⟩, 1),
    (⟨0,1,0,.e⟩, 1), (⟨0,-1,0,.e⟩, 1), (⟨0,0,1,.e⟩, 1), (⟨0,0,-1,.e⟩, 1)
  ]
def IsMidpointConvex3 (R : RatQ → RatQ → RatQ → RatQ) : Prop :=
  ∀ x1 y1 z1 x2 y2 z2 : RatQ,
    RatQ.le
      (R (RatQ.mul RatQ.half (RatQ.add x1 x2))
         (RatQ.mul RatQ.half (RatQ.add y1 y2))
         (RatQ.mul RatQ.half (RatQ.add z1 z2)))
      (RatQ.mul RatQ.half (RatQ.add (R x1 y1 z1) (R x2 y2 z2)))
def IsV4Symmetric3 (R : RatQ → RatQ → RatQ → RatQ) : Prop :=
  (∀ x1 y1 z1 x2 y2 z2,
    RatQ.eqv x1 x2 → RatQ.eqv y1 y2 → RatQ.eqv z1 z2 →
    RatQ.eqv (R x1 y1 z1) (R x2 y2 z2)) ∧
  (∀ x y z, RatQ.eqv (R x (RatQ.neg y) (RatQ.neg z)) (R x y z)) ∧
  (∀ x y z, RatQ.eqv (R (RatQ.neg x) y (RatQ.neg z)) (R x y z)) ∧
  (∀ x y z, RatQ.eqv (R (RatQ.neg x) (RatQ.neg y) z) (R x y z))
def InLinearAmoeba (rx ry rz : Int) : Prop :=
  0 < rx ∧ 0 < ry ∧ 0 < rz ∧
  1 ≤ rx + ry + rz ∧ rx ≤ 1 + ry + rz ∧ ry ≤ 1 + rx + rz ∧ rz ≤ 1 + rx + ry
def InQuadAmoeba (rx ry rz : Int) : Prop :=
  0 < rx ∧ 0 < ry ∧ 0 < rz ∧
  1 ≤ rx * ry + ry * rz + rz * rx ∧
  rx * ry ≤ 1 + ry * rz + rz * rx ∧
  ry * rz ≤ 1 + rx * ry + rz * rx ∧
  rz * rx ≤ 1 + rx * ry + ry * rz
structure Mat2 (R : Type) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R
  deriving DecidableEq, Repr
def Mat2.mul {R : Type} [SimpleCommRing R] (A B : Mat2 R) : Mat2 R :=
  let m := SimpleCommRing.mul; let a := SimpleCommRing.add
  ⟨a (m A.a00 B.a00) (m A.a01 B.a10), a (m A.a00 B.a01) (m A.a01 B.a11),
   a (m A.a10 B.a00) (m A.a11 B.a10), a (m A.a10 B.a01) (m A.a11 B.a11)⟩
def Mat2.zero {R : Type} [SimpleCommRing R] : Mat2 R :=
  ⟨SimpleCommRing.zero, SimpleCommRing.zero, SimpleCommRing.zero, SimpleCommRing.zero⟩
def haahDirac2 {R : Type} [SimpleCommRing R] (fval gval : R) : Mat2 R :=
  ⟨SimpleCommRing.zero, fval, gval, SimpleCommRing.zero⟩
structure Perm4 where
  p0 : Fin 4
  p1 : Fin 4
  p2 : Fin 4
  p3 : Fin 4
  deriving DecidableEq, Repr
namespace Perm4
def apply (π : Perm4) (i : Fin 4) : Fin 4 :=
  match i with
  | ⟨0, _⟩ => π.p0
  | ⟨1, _⟩ => π.p1
  | ⟨2, _⟩ => π.p2
  | ⟨3, _⟩ => π.p3
def comp (π σ : Perm4) : Perm4 :=
  ⟨π.apply σ.p0, π.apply σ.p1, π.apply σ.p2, π.apply σ.p3⟩
def id : Perm4 := ⟨0, 1, 2, 3⟩
def s1 : Perm4 := ⟨1, 0, 2, 3⟩
def s2 : Perm4 := ⟨0, 2, 1, 3⟩
def s3 : Perm4 := ⟨0, 1, 3, 2⟩
def gardamLoopX1 : Perm4 := ⟨0, 2, 1, 3⟩
def gardamLoopX2 : Perm4 := ⟨2, 3, 1, 0⟩
def gardamLoopZ2 : Perm4 := ⟨1, 0, 3, 2⟩
def closeStep (gens cur : List Perm4) : List Perm4 :=
  cur.foldl (fun acc x =>
    gens.foldl (fun acc2 g =>
      let y := comp g x
      if acc2.contains y then acc2 else y :: acc2) acc) cur
def subgroupOrderLoop (gens : List Perm4) : Nat → List Perm4 → List Perm4
  | 0, cur => cur
  | n + 1, cur =>
    let nxt := closeStep gens cur
    if nxt.length == cur.length then cur else subgroupOrderLoop gens n nxt
def subgroupOrder (gens : List Perm4) : Nat :=
  (subgroupOrderLoop gens 30 [id]).length
end Perm4
end PromislowFracton
namespace PromislowFracton.Challenge
open PromislowFracton
def T1a_PromislowGroupTorsionFree : Prop :=
  (∀ g : ElemP, ElemP.mul ElemP.one g = g ∧ ElemP.mul g ElemP.one = g) ∧
  (∀ g₁ g₂ g₃ : ElemP, ElemP.mul (ElemP.mul g₁ g₂) g₃ = ElemP.mul g₁ (ElemP.mul g₂ g₃)) ∧
  (∀ g : ElemP, ElemP.mul g (ElemP.inv g) = ElemP.one ∧ ElemP.mul (ElemP.inv g) g = ElemP.one) ∧
  (ElemP.mul (ElemP.mul (ElemP.inv ElemP.genA) ElemP.genY) ElemP.genA = ElemP.inv ElemP.genY) ∧
  (ElemP.mul (ElemP.mul (ElemP.inv ElemP.genB) ElemP.genX) ElemP.genB = ElemP.inv ElemP.genX) ∧
  (ElemP.mul ElemP.genA ElemP.genB ≠ ElemP.mul ElemP.genB ElemP.genA) ∧
  (∀ g : ElemP, ∀ n : Nat, 0 < n → ElemP.pow g n = ElemP.one → g = ElemP.one)
def T1b_FaithfulFourBandBlochHomomorphism : Prop :=
  ∀ (R : Type) [SimpleCommRing R],
    (∀ pt : TorusPt R, GroupRingElem.blochEval (GroupRingElem.one : GroupRingElem R) pt = Mat4.one) ∧
    (∀ u v : GroupRingElem R, ∀ pt : TorusPt R,
      GroupRingElem.blochEval (GroupRingElem.add u v) pt =
        Mat4.add (GroupRingElem.blochEval u pt) (GroupRingElem.blochEval v pt)) ∧
    (∀ u v : GroupRingElem R, ∀ pt : TorusPt R,
      GroupRingElem.blochEval (GroupRingElem.mul u v) pt =
        Mat4.mul (GroupRingElem.blochEval u pt) (GroupRingElem.blochEval v pt)) ∧
    (∀ u : GroupRingElem R,
      (∀ row col pt, GroupRingElem.psiFormal u row col pt = SimpleCommRing.zero) →
      ∀ g : ElemP, GroupRingElem.coeff u g = SimpleCommRing.zero)
def T1c_UniversalV4DeterminantInvariance : Prop :=
  (∀ (c : Coset) (u : GroupRingElem Int) (E : Int) (pt : TorusPt Int),
    Mat4.det4 (Mat4.shift (GroupRingElem.blochEval u (TorusPt.v4 c pt)) E) =
      Mat4.det4 (Mat4.shift (GroupRingElem.blochEval u pt) E)) ∧
  (∀ pt : Int × Int × Int, (∀ c : Coset, v4Act c pt = pt) ↔ pt = (0, 0, 0))
def T1d_EightSignPointFactorization : Prop :=
  ∀ P Q R_ S : Int,
    (Mat4.det4 (blochAtSign P Q R_ S 1 1 1) =
      (P + Q + R_ + S) * (P + Q - R_ - S) * (P - Q + R_ - S) * (P - Q - R_ + S)) ∧
    (Mat4.det4 (blochAtSign P Q R_ S 1 1 (-1)) =
      (P * P - Q * Q - R_ * R_ + S * S) * (P * P - Q * Q - R_ * R_ + S * S)) ∧
    (Mat4.det4 (blochAtSign P Q R_ S 1 (-1) 1) =
      (P * P - Q * Q + R_ * R_ - S * S) * (P * P - Q * Q + R_ * R_ - S * S)) ∧
    (Mat4.det4 (blochAtSign P Q R_ S (-1) 1 1) =
      (P * P + Q * Q - R_ * R_ - S * S) * (P * P + Q * Q - R_ * R_ - S * S)) ∧
    (Mat4.det4 (blochAtSign P Q R_ S (-1) (-1) (-1)) =
      (P * P + Q * Q + R_ * R_ + S * S) * (P * P + Q * Q + R_ * R_ + S * S)) ∧
    (Mat4.det4 (blochAtSign P Q R_ S 1 (-1) (-1)) =
      ((P + Q) * (P + Q) + (R_ + S) * (R_ + S)) * ((P - Q) * (P - Q) + (R_ - S) * (R_ - S))) ∧
    (Mat4.det4 (blochAtSign P Q R_ S (-1) 1 (-1)) =
      ((P + R_) * (P + R_) + (Q + S) * (Q + S)) * ((P - R_) * (P - R_) + (Q - S) * (Q - S))) ∧
    (Mat4.det4 (blochAtSign P Q R_ S (-1) (-1) 1) =
      ((P - S) * (P - S) + (Q + R_) * (Q + R_)) * ((P + S) * (P + S) + (Q - R_) * (Q - R_)))
def T1e_GardamUnitMod4AndHenselTower : Prop :=
  (gardamAlpha.length = 21 ∧ gardamBeta.length = 21 ∧
   zpMulMod 2 gardamAlpha gardamBeta = zpOne ∧ zpMulMod 2 gardamBeta gardamAlpha = zpOne) ∧
  (let d := lpDet4 (zpBlochMat gardamAlpha)
   d.length = 89 ∧ lpLookup d (0, 0, 0) = 97 ∧ lpSumCoeffs d = 945 ∧
   lpIsV4Invariant d = true ∧ spMod 2 d = lpOne ∧ spMod 4 d = lpOne)
def T1f_ExhaustiveNoSignLiftGardamSupport : Prop :=
  ∀ (p0 p1 p2 p3 p4 p5 p6 p7 q0 q1 q2 q3 r0 r1 r2 r3 s0 s1 s2 s3 s4 : Int),
    IsSign p0 → IsSign p1 → IsSign p2 → IsSign p3 →
    IsSign p4 → IsSign p5 → IsSign p6 → IsSign p7 →
    IsSign q0 → IsSign q1 → IsSign q2 → IsSign q3 →
    IsSign r0 → IsSign r1 → IsSign r2 → IsSign r3 →
    IsSign s0 → IsSign s1 → IsSign s2 → IsSign s3 → IsSign s4 →
    ¬ (∀ sx sy sz, IsSign sx → IsSign sy → IsSign sz →
        IsSign (Mat4.det4 (blochAtSign
          (evalPSign p0 p1 p2 p3 p4 p5 p6 p7 sx sy sz)
          (evalQSign q0 q1 q2 q3 sx sy sz)
          (evalRSign r0 r1 r2 r3 sx sy sz)
          (evalSSign s0 s1 s2 s3 s4 sx sy sz) sx sy sz)))
def T1g_SurjunctiveReversibleLinearCA : Prop :=
  let phiA := linCA (zpToBoolElem gardamAlpha)
  let phiB := linCA (zpToBoolElem gardamBeta)
  (∀ cfg : ElemP → Bool, phiA (phiB cfg) = cfg) ∧
  (∀ cfg : ElemP → Bool, phiB (phiA cfg) = cfg) ∧
  (∀ k : ElemP, ∀ cfg : ElemP → Bool, phiA (leftShift k cfg) = leftShift k (phiA cfg))
def T2a_NonAbelianUnitTwistedCSSCommutation : Prop :=
  ∀ (R : Type) (add mul : R → R → R) (neg star : R → R) (zero one : R),
    (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
    (∀ x, mul x one = x) →
    (∀ x, add x (neg x) = zero) →
    (∀ x y, mul x (neg y) = neg (mul x y)) →
    (∀ x y, star (mul x y) = mul (star y) (star x)) →
    (∀ x, star (star x) = x) →
    (∀ x, star (neg x) = neg (star x)) →
    ∀ f g u v : R, mul f g = mul g f → mul u v = one →
    add (mul (mul f u) (star (mul (star g) (star v))))
        (mul (mul g u) (star (neg (mul (star f) (star v))))) = zero
def T2b_SignedHaah64DiscriminantClassification : Prop :=
  (all64Signs.length = 64) ∧
  (countWithDet (-12) = 12 ∧ countWithDet (-8) = 16 ∧ countWithDet (-4) = 4 ∧
   countWithDet 4 = 4 ∧ countWithDet 8 = 16 ∧ countWithDet 12 = 12) ∧
  (∀ a1 a2 a3 b1 b2 b3 : Int,
    IsSign a1 → IsSign a2 → IsSign a3 → IsSign b1 → IsSign b2 → IsSign b3 →
    let d := signedHaahConicDet a1 a2 a3 b1 b2 b3
    (d = -12 ∨ d = -8 ∨ d = -4 ∨ d = 4 ∨ d = 8 ∨ d = 12) ∧
    (∀ p : Nat, p ≥ 5 → IsPrimeNat p → d % (p : Int) ≠ 0)) ∧
  (∀ x y : Int,
    (x * x + x * y - y * y + x - y + 1 - ((x - 1) * (x - 1) + (x - 1) * y - y * y)) % 3 = 0) ∧
  (∀ x y : F4,
    let add := SimpleCommRing.add (R := F4)
    let mul := SimpleCommRing.mul (R := F4)
    mul (add (add x (mul F4.w y)) F4.w2) (add (add x (mul F4.w2 y)) F4.w) =
      add (add (add (add (add (mul x x) (mul x y)) (mul y y)) x) y) F4.one)
def T2c_UniversalAllPrimeNoStrings : Prop :=
  (∀ (K : Type) [SimpleIntegralDomain K],
    SimpleCommRing.ofNat (R := K) 2 ≠ SimpleCommRing.zero →
    (∃ rx : K, cc1Px rx = SimpleCommRing.zero) →
    (∃ ry : K, cc1Py ry = SimpleCommRing.zero) →
    (∃ rz : K, cc1Pz rz = SimpleCommRing.zero) →
    ∀ (a b c : Int) (lam : K), lam ≠ SimpleCommRing.zero →
    (let d := -(a + b + c)
     ∀ t : K,
      SimpleCommRing.mul
        (SimpleCommRing.mul (SimpleCommRing.npow (cc1Px t) (posPart a))
                            (SimpleCommRing.npow (cc1Py t) (posPart b)))
        (SimpleCommRing.mul (SimpleCommRing.npow (cc1Pz t) (posPart c))
                            (SimpleCommRing.npow (cc1D t)  (posPart d))) =
      SimpleCommRing.mul lam
        (SimpleCommRing.mul
          (SimpleCommRing.mul (SimpleCommRing.npow (cc1Px t) (negPart a))
                              (SimpleCommRing.npow (cc1Py t) (negPart b)))
          (SimpleCommRing.mul (SimpleCommRing.npow (cc1Pz t) (negPart c))
                              (SimpleCommRing.npow (cc1D t)  (negPart d))))) →
    a = 0 ∧ b = 0 ∧ c = 0) ∧
  (∀ (a b c : Int) (lam : F4), lam ≠ F4.zero →
    (∀ t : F4,
      let x := SimpleCommRing.add (SimpleCommRing.mul F4.w t) F4.w2
      let y := t
      let z := SimpleCommRing.add (SimpleCommRing.mul F4.w2 t) F4.w
      SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.npow x (posPart a))
                                             (SimpleCommRing.npow y (posPart b)))
                         (SimpleCommRing.npow z (posPart c)) =
      SimpleCommRing.mul lam
        (SimpleCommRing.mul (SimpleCommRing.mul (SimpleCommRing.npow x (negPart a))
                                                (SimpleCommRing.npow y (negPart b)))
                            (SimpleCommRing.npow z (negPart c)))) →
    a = 0 ∧ b = 0 ∧ c = 0)
def T2d_OddPrimeTorsionAndP23Threshold : Prop :=
  (∀ p : Nat, p ≥ 3 → p % 2 = 1 → (1 + 1 + 1 + 1) % p ≠ 0) ∧
  (∀ p : Nat, p ≥ 3 →
    let m1 := p - 1
    (1 + m1 + 1 + m1) % p = 0 ∧ (1 + m1 * 1 + 1 * m1 + m1 * m1) % p = 0) ∧
  (hasOddOrderRootFp 3 = false ∧ hasOddOrderRootFp 5 = false ∧ hasOddOrderRootFp 7 = false ∧
   hasOddOrderRootFp 11 = false ∧ hasOddOrderRootFp 13 = false ∧
   hasOddOrderRootFp 17 = false ∧ hasOddOrderRootFp 19 = false) ∧
  (hasOddOrderRootFp 23 = true ∧ hasOddOrderRootFp 31 = true)
def T2e_NonAbelianHWFractonCodes : Prop :=
  let hx1 := zpMulFastMod 2 haahF_P gardamAlpha
  let hx2 := zpMulFastMod 2 haahG_P gardamAlpha
  let hz1 := zpMulFastMod 2 (zpStar haahG_P) (zpStar gardamBeta)
  let hz2 := zpMulFastMod 2 (zpStar haahF_P) (zpStar gardamBeta)
  let commMod2 := spMod 2 (zpAdd (zpMulFast hx1 (zpStar hz1)) (zpMulFast hx2 (zpStar hz2)))
  let commZ := zpSub (zpMulFast (zpMulFast haahF_P gardamAlpha) (zpStar (zpMulFast (zpStar haahG_P) (zpStar gardamBeta))))
                     (zpMulFast (zpMulFast haahG_P gardamAlpha) (zpStar (zpMulFast (zpStar haahF_P) (zpStar gardamBeta))))
  hx1.length = 52 ∧ hx2.length = 52 ∧ hz1.length = 52 ∧ hz2.length = 56 ∧
  commMod2 = [] ∧ commZ.length = 342 ∧
  zpMulFast hwIntrinsicF hwIntrinsicG = zpMulFast hwIntrinsicG hwIntrinsicF ∧
  zpMulFast hwIntrinsicF [(ElemP.genX, 1)] ≠ zpMulFast [(ElemP.genX, 1)] hwIntrinsicF
def T3a_V4ConvexRonkinOriginMinimum : Prop :=
  ∀ (R : RatQ → RatQ → RatQ → RatQ),
    IsMidpointConvex3 R → IsV4Symmetric3 R →
    ∀ x y z : RatQ, RatQ.le (R (RatQ.ofInt 0) (RatQ.ofInt 0) (RatQ.ofInt 0)) (R x y z)
def T3b_HaahAmoebaAndEP2Jordan : Prop :=
  (InLinearAmoeba 1 1 1 ∧ InQuadAmoeba 1 1 1) ∧
  (∀ r : Int, 1 ≤ r → InLinearAmoeba r r r ∧ InQuadAmoeba r r r) ∧
  (∀ r : Int, 4 ≤ r → ¬ InLinearAmoeba r 1 1) ∧
  (∀ (R : Type) [SimpleIntegralDomain R] (gval : R),
    gval ≠ SimpleCommRing.zero →
    let H := haahDirac2 (R := R) SimpleCommRing.zero gval
    H ≠ Mat2.zero ∧
    Mat2.mul H H = Mat2.zero ∧
    (∀ v0 v1 : R,
      SimpleCommRing.add (SimpleCommRing.mul H.a10 v0) (SimpleCommRing.mul H.a11 v1) = SimpleCommRing.zero →
      v0 = SimpleCommRing.zero))
def T3c_ArtinB4AndFullS4Monodromy : Prop :=
  (Perm4.comp (Perm4.comp Perm4.s1 Perm4.s2) Perm4.s1 =
    Perm4.comp (Perm4.comp Perm4.s2 Perm4.s1) Perm4.s2) ∧
  (Perm4.comp (Perm4.comp Perm4.s2 Perm4.s3) Perm4.s2 =
    Perm4.comp (Perm4.comp Perm4.s3 Perm4.s2) Perm4.s3) ∧
  (Perm4.comp Perm4.s1 Perm4.s3 = Perm4.comp Perm4.s3 Perm4.s1) ∧
  (Perm4.comp Perm4.gardamLoopX1 Perm4.gardamLoopX2 ≠
    Perm4.comp Perm4.gardamLoopX2 Perm4.gardamLoopX1) ∧
  (Perm4.comp Perm4.gardamLoopX1 Perm4.gardamLoopX1 = Perm4.id) ∧
  (Perm4.comp (Perm4.comp Perm4.gardamLoopX2 Perm4.gardamLoopX2)
    (Perm4.comp Perm4.gardamLoopX2 Perm4.gardamLoopX2) = Perm4.id) ∧
  (Perm4.subgroupOrder [Perm4.gardamLoopX1, Perm4.gardamLoopX2] = 24)
def AllPromislowFractonTheorems : Prop :=
  T1a_PromislowGroupTorsionFree ∧
  T1b_FaithfulFourBandBlochHomomorphism ∧
  T1c_UniversalV4DeterminantInvariance ∧
  T1d_EightSignPointFactorization ∧
  T1e_GardamUnitMod4AndHenselTower ∧
  T1f_ExhaustiveNoSignLiftGardamSupport ∧
  T1g_SurjunctiveReversibleLinearCA ∧
  T2a_NonAbelianUnitTwistedCSSCommutation ∧
  T2b_SignedHaah64DiscriminantClassification ∧
  T2c_UniversalAllPrimeNoStrings ∧
  T2d_OddPrimeTorsionAndP23Threshold ∧
  T2e_NonAbelianHWFractonCodes ∧
  T3a_V4ConvexRonkinOriginMinimum ∧
  T3b_HaahAmoebaAndEP2Jordan ∧
  T3c_ArtinB4AndFullS4Monodromy
end PromislowFracton.Challenge
namespace PromislowFracton.Palomar
open PromislowFracton.Challenge
public theorem t1a_promislow_group_torsion_free : T1a_PromislowGroupTorsionFree := by sorry
public theorem t1b_faithful_four_band_bloch_homomorphism : T1b_FaithfulFourBandBlochHomomorphism := by sorry
public theorem t1c_universal_v4_determinant_invariance : T1c_UniversalV4DeterminantInvariance := by sorry
public theorem t1d_eight_sign_point_factorization : T1d_EightSignPointFactorization := by sorry
public theorem t1e_gardam_unit_mod4_and_hensel_tower : T1e_GardamUnitMod4AndHenselTower := by sorry
public theorem t1f_exhaustive_no_sign_lift_gardam_support : T1f_ExhaustiveNoSignLiftGardamSupport := by sorry
public theorem t1g_surjunctive_reversible_linear_ca : T1g_SurjunctiveReversibleLinearCA := by sorry
public theorem t2a_nonabelian_unit_twisted_css_commutation : T2a_NonAbelianUnitTwistedCSSCommutation := by sorry
public theorem t2b_signed_haah_64_discriminant_classification : T2b_SignedHaah64DiscriminantClassification := by sorry
public theorem t2c_universal_all_prime_no_strings : T2c_UniversalAllPrimeNoStrings := by sorry
public theorem t2d_odd_prime_torsion_and_p23_threshold : T2d_OddPrimeTorsionAndP23Threshold := by sorry
public theorem t2e_nonabelian_hw_fracton_codes : T2e_NonAbelianHWFractonCodes := by sorry
public theorem t3a_v4_convex_ronkin_origin_minimum : T3a_V4ConvexRonkinOriginMinimum := by sorry
public theorem t3b_haah_amoeba_and_ep2_jordan : T3b_HaahAmoebaAndEP2Jordan := by sorry
public theorem t3c_artin_b4_and_full_s4_monodromy : T3c_ArtinB4AndFullS4Monodromy := by sorry
public theorem prove_all_promislow_fracton_theorems : AllPromislowFractonTheorems := by sorry
end PromislowFracton.Palomar

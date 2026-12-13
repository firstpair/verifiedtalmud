import VerifiedTalmud.Catalog

namespace Talmud.JointMeasures
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Orlah 2:1:1 and 2:2:1–3.
DISPUTE: distinguish the written numerals and Rabbi Eleazar's correction.
MODELING: test two readings under the explicit 1+200 ratio, keeping
prior status fixed. This is not a reconstruction of the entire law. -/

inductive Reading where | text | corrected
  deriving DecidableEq

def witness : Reading → Option Person
  | .text => none
  | .corrected => some «rabbi-elazar-b-pedat»

inductive Count where | ordinary | joint
  deriving DecidableEq

/-- The printed Hebrew ends the opening correction with terumah.
For the joint test follow the English editor's bracketed orlah. -/
def teacher : Count → Option Person
  | .ordinary => none
  | .joint => some «rebbi-curius»

def enough (c : Count) (ordinary prior later : Nat) : Prop :=
  200 * later ≤ ordinary + if c = .joint then prior else 0

theorem necessary_contribution (v : Count) (h : teacher v = some «rebbi-curius»)
    (o p n : Nat) :
    (enough v o p n ∧ ¬ enough .ordinary o p n) ↔
      0 < 200*n - o ∧ 200*n - o ≤ p := by
  cases v <;> simp [teacher,enough] at *
  omega

/-- The first example: count half-seahs. One seah of terumah
contributes two units, the later three qab one unit. -/
def firstBase (r : Reading) := if r = .text then 200 else 198

theorem decisive_numeral (c : Count) (h : teacher c = some «rebbi-curius»)
    (r : Reading) :
    (enough c (firstBase r) 2 1 ∧ ¬ enough .ordinary (firstBase r) 2 1) ↔
      witness r = some «rabbi-elazar-b-pedat» := by
  cases c <;> simp [teacher] at h
  cases r <;> simp [enough,firstBase,witness]

theorem reverse_test (r : Reading) (h : witness r = some «rabbi-elazar-b-pedat»)
    (n : Nat) :
    ¬ (100*2 ≤ firstBase r + n ∧ enough .joint (firstBase r) 2 n) := by
  cases r <;> simp [witness] at h
  simp [firstBase,enough]
  omega

/-- Second example: choose any positive scale for one seah.
The next portion is one seah plus an extra quantity in that scale.
Assume for this numerical test that the entire prior portion counts. -/
def base (r : Reading) (scale : Nat) :=
  if r = .text then 200 * scale else 199 * scale

theorem excess_limit (s e : Nat) :
    enough .joint (base .text s) s (s+e) ↔ e ≤ s / 200 := by
  simp [enough,base]
  omega

theorem no_positive_extra (r : Reading) (h : witness r = some «rabbi-elazar-b-pedat»)
    (s e : Nat) : enough .joint (base r s) s (s+e) ↔ e = 0 := by
  cases r <;> simp [witness] at h
  simp [enough,base]
  omega

theorem distinguishing_scales (r : Reading) (h : witness r = some «rabbi-elazar-b-pedat»)
    (s : Nat) :
    (∃ e, enough .joint (base .text s) s (s+e) ∧
      ¬ enough .joint (base r s) s (s+e)) ↔ 200 ≤ s := by
  constructor
  · rintro ⟨e,a,b⟩
    rw [excess_limit] at a
    rw [no_positive_extra r h] at b
    omega
  · intro large
    exact ⟨1,(excess_limit ..).mpr (by omega), fun ok => by
      have bad := (no_positive_extra r h s 1).mp ok
      contradiction⟩

/-- 2:1:1: distinct from the sequential examples. At a fixed
eligible base compare aggregation with separate quantitative tests.
Flavor is excluded. -/
def separate (o a b : Nat) := 200*a ≤ o ∧ 200*b ≤ o

theorem aggregation_gap (o a b : Nat) :
    (separate o a b ∧ ¬ 200*(a+b) ≤ o) ↔
    max a b ≤ o/200 ∧ o/200 < a+b := by
  unfold separate
  omega

theorem both_contribute (a b : Nat) :
    (∃ o, separate o a b ∧ ¬ 200*(a+b) ≤ o) ↔ 0 < a ∧ 0 < b := by
  constructor
  · rintro ⟨o,⟨_,_⟩,_⟩
    omega
  · rintro ⟨_,_⟩
    refine ⟨200 * max a b,?_⟩
    unfold separate
    omega

end Talmud.JointMeasures

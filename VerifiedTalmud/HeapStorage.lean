import VerifiedTalmud.Catalog

namespace Talmud.HeapStorage
open Catalog
set_option autoImplicit false

/-! The three locations are in one bet seah. We separate
the heap count and size test from methods of marking storage. -/
def inMeasure (p : Person) (a b c : Nat) :=
  p = «shimon-bar-yochai» ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c

def marked (up down : Nat) := 3 ≤ up ∨ 3 ≤ down

def meets (p : Person) (u d : Nat) (rock : Prop) :=
  (p = «rabbi-meir» ∧ marked u d) ∨
  (p = «rabbi-elazar-b-azaryah» ∧ (marked u d ∨ rock))

theorem distribute (n : Nat) :
    (∃ a b c, inMeasure «shimon-bar-yochai» a b c ∧ a+b+c = n) ↔ 9 ≤ n := by
  constructor
  · rintro ⟨a,b,c,⟨_,ha,hb,hc⟩,e⟩
    omega
  · intro h
    exact ⟨3,3,n-6,⟨rfl,by decide,by decide,by omega⟩,by omega⟩

theorem tenth (a b c : Nat) (h : inMeasure «shimon-bar-yochai» a b c) :
    10 ≤ a+b+c ↔ 3 < a ∨ 3 < b ∨ 3 < c := by
  rcases h with ⟨_,x,y,z⟩
  omega

theorem only_rock (u d : Nat) (r : Prop) :
    meets «rabbi-elazar-b-azaryah» u d r ∧ ¬meets «rabbi-meir» u d r ↔
    r ∧ u < 3 ∧ d < 3 := by
  have h : «rabbi-meir» ≠ «rabbi-elazar-b-azaryah» := by decide
  simp [meets,h,Ne.symm h,marked]
  grind

theorem cannot_add :
    ∃ u d, 3 ≤ u+d ∧ ¬marked u d :=
  ⟨2,1,by decide,by simp [marked]⟩

end Talmud.HeapStorage

import VerifiedTalmud.Catalog

namespace Talmud.SparsePlural
open Catalog
set_option autoImplicit false

/- Every cardinality at least the grammatical minimum remains
   possible. Ask what lower bound all such cardinalities support. -/
def secure (p : Person) (least proposed : Nat) :=
  p = «rabbi-akiva» ∧ ∀ n, least ≤ n → proposed ≤ n

theorem best (a b : Nat) :
    secure «rabbi-akiva» a b ∧ (∀ k, secure «rabbi-akiva» a k → k≤b) ↔ b = a := by
  constructor
  · rintro ⟨h,all⟩
    have r := h.2 a (Nat.le_refl _)
    have l := all a ⟨rfl,fun _ h => h⟩
    omega
  · rintro rfl
    exact ⟨⟨rfl,fun _ h => h⟩,fun k h => h.2 _ (Nat.le_refl _)⟩

def openRange (p : Person) (n : Nat) := p = «rabbi-nehemiyah» ∧ 2 ≤ n

theorem no_upper (k : Nat) :
    ∃ n, openRange «rabbi-nehemiyah» n ∧ k<n ∧ ¬secure «rabbi-akiva» 2 n := by
  refine ⟨k+3,⟨rfl,by omega⟩,by omega,?_⟩
  intro h
  have m := h.2 2 (Nat.le_refl _)
  omega

end Talmud.SparsePlural

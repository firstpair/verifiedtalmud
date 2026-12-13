import VerifiedTalmud.Catalog

namespace Talmud.LevirException
open Catalog
set_option autoImplicit false

def objection (p : Person) (claimants : Nat) (complete : Prop) :=
  p = «rabbi-akiva» ∧ (1 < claimants ∨ ¬complete)

theorem sole (n : Nat) (h : 0<n) (c : Prop) :
    objection «rabbi-akiva» n c ∧ ¬(1<n) ↔ n=1 ∧ ¬c := by
  unfold objection
  grind

theorem cannot_count (f : Nat → Prop) :
    ¬∀ n, 0<n → ∀ c, objection «rabbi-akiva» n c ↔ f n := by
  intro h
  have a := h 1 (by decide) True
  have b := h 1 (by decide) False
  simp [objection] at a b
  exact a b

end Talmud.LevirException

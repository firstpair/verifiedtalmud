import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 10b:10. Shmuel excludes Adar’s thirtieth day because it can be established as Nisan. The mistaken reading discounts this possibility.
MODEL: Compare exclusion on potential and actual establishment. Take the month’s first twenty-nine days as the reference baseline. This tests only the Nisan objection.
-/
namespace Talmud.AdarPotentialMonth
open Catalog

def test (v : Person) (potential actual : Prop) (day : Nat) := v=«shmuel-(amora)» ∧ 1≤day ∧ day≤30 ∧ (day=30 → ¬potential ∧ ¬actual)

theorem criterion (a : Prop) (d : Nat) :
    test «shmuel-(amora)» False a d ∧ ¬test «shmuel-(amora)» True a d ↔ d=30 ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    (∀ p a : Prop, test «shmuel-(amora)» p a d) ↔ 1≤d ∧ d≤29 := by
  constructor
  · intro h
    have k := h True True
    simp [test] at k <;> omega
  · intro k p a
    simp [test] <;> omega

end Talmud.AdarPotentialMonth

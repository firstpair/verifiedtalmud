import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 96b:10-12. Ulla’s dialogue presents two reasons for expected return, proximity and intercession. Different verses are offered against each.
MODEL: Test whether the cited replies jointly remove those two grounds. No endorsement of the speakers’ conclusions.
-/
namespace Talmud.IntercessionObjections
open Catalog

def test (v : Person) (near intercession distant absent : Prop) := v=«ulla» ∧ (near → distant) ∧ (intercession → absent)

theorem criterion (n d i a : Prop) :
    test «ulla» n i d a ∧ ¬test «ulla» n i d False ↔ (n → d) ∧ i ∧ a := by
  simp [test] at * <;> grind

theorem boundary (d a : Prop) :
    (∀ n i, test «ulla» n i d a) ↔ d ∧ a := by
  constructor
  · intro h
    simpa [test] using h True True
  · intro h n i
    simp [test] at * <;> grind

end Talmud.IntercessionObjections

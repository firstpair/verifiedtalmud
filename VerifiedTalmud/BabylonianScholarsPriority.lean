import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 33a:14. Ulla distinguishes reciprocal scholarly honor from precedence over one’s father in restoration of lost property.
MODEL: Compare scholars already entitled to mutual honor. Only a principal teacher enjoys the indicated priority in the father case.
-/
namespace Talmud.BabylonianScholarsPriority
open Catalog

def test (v : Person) (property principal : Prop) := v=«ulla» ∧ (¬property ∨ principal)

theorem criterion (p q : Prop) :
    test «ulla» False p ∧ test «ulla» False q ∧ ¬(test «ulla» True p ↔ test «ulla» True q) ↔ (p ↔ ¬q) := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    (∀ c : Prop, test «ulla» c p) ↔ p := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h c
    simp [test,h]

end Talmud.BabylonianScholarsPriority

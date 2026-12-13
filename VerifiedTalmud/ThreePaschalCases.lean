import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 83b:6-8. Three verses cover decreasing degrees of rejection of a Paschal offering.
MODEL: Use only the three indicated time and age states. Model a possible restrictive reading as requiring expiry of time, of age, or neither.
-/
namespace Talmud.ThreePaschalCases
open Catalog

def test (t a rt ra : Prop) := (rt → t) ∧ (ra → a)

theorem criterion (x y : Prop) :
    test True True x y ∧ ¬test True False x y ↔ y := by
  simp [test] at * <;> grind

theorem boundary (x y : Prop) :
    test True False x y ∧ ¬test False False x y ↔ x ∧ ¬y := by
  simp [test] at * <;> grind

end Talmud.ThreePaschalCases

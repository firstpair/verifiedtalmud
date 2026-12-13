import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 146b:9. Rav and Samuel disagree on intermediate felt but agree at both extremes.
MODEL: Use increasing stiffness with a lower and upper boundary for the middle class.
-/
namespace Talmud.FeltStiffnessClasses
open Catalog

def test (v : Person) (a b x : Nat) := a≤b ∧ (v=«rav» ∧ x<a ∨ v=«shmuel-(amora)» ∧ x≤b)

theorem criterion (a b x : Nat) :
    test «shmuel-(amora)» a b x ∧ ¬test «rav» a b x ↔ a≤x ∧ x≤b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b x y : Nat) (q : test «rav» a b x) (h : ¬test «shmuel-(amora)» a b y) :
    x+2≤y ∧ test «shmuel-(amora)» a b (y-(y-b)) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FeltStiffnessClasses

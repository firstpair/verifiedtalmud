import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 129a:24. Rav and Shmuel place tasting food before departure in the reported practice.
MODEL: Model only the sequence of events on an integer timeline, not the medical rationale. Assume a positive elapsed interval between tasting and departure.
-/
namespace Talmud.MealBeforeDeparture
open Catalog

def test (v w : Person) (t d : Nat) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (t<d)

theorem criterion (t d k : Nat) (h : test «rav» «shmuel-(amora)» t d) :
    test «rav» «shmuel-(amora)» (t+k) d ↔ k<d-t := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (t d a b : Nat) (h : test «rav» «shmuel-(amora)» t d) :
    test «rav» «shmuel-(amora)» (t+a) (d+b) ↔ a-b<d-t := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.MealBeforeDeparture

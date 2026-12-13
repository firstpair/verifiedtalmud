import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 4a:20. Rabbi Shimon ben Menasya discusses two levels in separate beds. Rabbi Elazar son of Rabbi Shimon extends to one bed.
MODEL: Compare explicit coverage of upward lifting, not all irrigation rules.
-/
namespace Talmud.GardenBedElevation
open Catalog

def test (v : Person) (low high : Nat) (sameBed : Prop) := low<high ∧ (v=«rabbi-shimon-b-menasya» ∧ ¬sameBed ∨ v=«rabbi-elazar-b-shimon»)

theorem criterion (l h : Nat) (s : Prop) :
    test «rabbi-elazar-b-shimon» l h s ∧ ¬test «rabbi-shimon-b-menasya» l h s ↔ l<h ∧ s := by
  simp [test,«rabbi-shimon-b-menasya»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (l h k : Nat) :
    (test «rabbi-elazar-b-shimon» (l+k) h True ∧ ¬test «rabbi-shimon-b-menasya» (l+k) h True) ↔ k<h-l := by
  simp [test,«rabbi-shimon-b-menasya»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.GardenBedElevation

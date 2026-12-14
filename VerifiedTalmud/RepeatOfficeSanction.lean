import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 17a:17-18. Rav Huna’s Usha report allows escalation on repetition and Reish Lakish bars public ostracism of a scholar.
MODEL: Restrict to a scholar holding the specified office. Test escalation once repeated, with public action as an independent restriction.
-/
namespace Talmud.RepeatOfficeSanction
open Catalog

def test (v : Person) (r p : Prop) := v=«rav-huna» ∧ r ∨ v=«rabbi-shimon-b-lakish» ∧ r ∧ ¬p

theorem criterion (r p : Prop) :
    test «rav-huna» r p ∧ ¬test «rabbi-shimon-b-lakish» r p ↔ r ∧ p := by
  simp [test,«rav-huna»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (r p : Prop) :
    ¬test «rav-huna» r p ∧ test «rabbi-shimon-b-lakish» True p ↔ ¬r ∧ ¬p := by
  simp [test,«rav-huna»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RepeatOfficeSanction

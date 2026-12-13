import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 65b:10-11. One accepts Ben Beroka and the other rejects him. The Gemara reads Ammi and Assi’s reaction as challenging Abbahu’s affirmative report about Yoḥanan.
MODEL: Parameterize whether that reaction rules out the report. Preserve disagreement in either case.
-/
namespace Talmud.BerokaReportAttribution
open Catalog

def test (v : Person) (other : Person) (reaction y l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ other=«rabbi-yehoshua-b-levi» ∧ (y ↔ ¬l) ∧ (reaction → ¬y)

theorem criterion (y l : Prop) :
    test «rabbi-yochanan-b-napacha» «rabbi-yehoshua-b-levi» True y l ↔ ¬y ∧ l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (r : Prop) :
    (test «rabbi-yochanan-b-napacha» «rabbi-yehoshua-b-levi» r True False ∧ test «rabbi-yochanan-b-napacha» «rabbi-yehoshua-b-levi» r False True) ↔ ¬r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.BerokaReportAttribution

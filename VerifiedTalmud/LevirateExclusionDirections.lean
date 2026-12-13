import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:5:4. Rabbi Yohanan’s reported account of the Sages excludes both origins of the condition in both directions.
MODEL: Track only this exclusion for acquired or congenital status and possible halitza or levirate in either direction. The absence of this bar does not imply eligibility.
-/
namespace Talmud.LevirateExclusionDirections
open Catalog

def test (v : Person) (a c h l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (((a ∨ c) → ¬h ∧ ¬l))

theorem criterion (a c h l : Prop) (q : test «rabbi-yochanan-b-napacha» a c h l) (k : h ∨ l) :
    ¬a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (a c h l : Prop) (q : ¬test «rabbi-yochanan-b-napacha» a c h l) :
    test «rabbi-yochanan-b-napacha» False c h l ↔ a ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.LevirateExclusionDirections

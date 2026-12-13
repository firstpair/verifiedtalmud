import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 30b:3. Rav reports a proposal to suppress Ecclesiastes for contradictions and retention because both ends contain Torah.
MODEL: Model the stated objection subject to that combined exception alone.
-/
namespace Talmud.EcclesiastesRetention
open Catalog

def test (v : Person) (c t e : Prop) := v=«rav» ∧ (c ∧ ¬(t ∧ e))

theorem criterion (c t e : Prop) :
    c ∧ ¬test «rav» c t e ↔ c ∧ t ∧ e := by
  simp [test] at * <;> grind

theorem boundary (c t : Prop) :
    test «rav» c t False ∧ ¬test «rav» c t True ↔ c ∧ t := by
  simp [test] at * <;> grind

end Talmud.EcclesiastesRetention

import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 68b:3-6. Rav Nahman bar Isaac reconciles Rabbi Judah and Rabban Yohanan ben Zakkai over the whole day of waving.
MODEL: Model the shared whole-day restriction and the two explanations for the word instituted. Let t record an underlying Torah basis, r a solely rabbinic rule and d an interpretive enactment. Compare only these two readings.
-/
namespace Talmud.OmerDecreeAttribution
open Catalog

def test (v : Person) (t r d : Prop) := v=«rav-nahman-b-yitzhak» ∧ ((r ↔ ¬t) ∧ (d ↔ t))

theorem criterion (t r d : Prop) (q : test «rav-nahman-b-yitzhak» t r d) :
    (¬r ↔ d) ∧ ¬(r ∧ d) := by
  simp [test] at * <;> grind

theorem boundary (t r d : Prop) (q : test «rav-nahman-b-yitzhak» t r d) :
    test «rav-nahman-b-yitzhak» (¬t) (¬r) (¬d) ∧ ¬test «rav-nahman-b-yitzhak» (¬t) r d := by
  simp [test] at * <;> grind

end Talmud.OmerDecreeAttribution

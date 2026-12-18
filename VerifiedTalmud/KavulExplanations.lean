import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 54a:3-4. Huna invokes wealth leading to a lack of labor and Naḥman bar Isaac invokes unproductive ground.
MODEL: Compare the two explanations for disappointing output. Wealth alone supplies no inference of idleness outside the account.
-/
namespace Talmud.KavulExplanations
open Catalog

def test (v : Person) (wealth idle poorSoil : Prop) := v=«rav-huna» ∧ wealth ∧ idle ∨ v=«rav-nahman-b-yitzhak» ∧ poorSoil

def attribution3 : List String := ["מאי", "ארץ", "כבול", "א\"ר", "הונא", "שהיו", "בה", "בני", "אדם", "שמכובלין", "בכסף", "ובזהב", "אמר", "ליה", "רבא", "אי", "הכי", "היינו", "דכתיב", "((מלכים", "א", "ט,", "יב)", "כי", "לא)", "ישרו", "בעיניו", "מפני", "שמכובלין", "בכסף", "ובזהב", "לא", "ישרו", "בעיניו", "אמר", "ליה", "אין", "כיון", "דעתירי", "ומפנקי", "לא", "עבדי", "עבידתא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution3.drop 14).take 1 = ["רבא"]) else
  false

theorem criterion (w i s : Prop) :
    (participant «rava» = true) ∧
    (test «rav-nahman-b-yitzhak» w i s ∧ ¬test «rav-huna» w i s ↔ s ∧ (¬w ∨ ¬i)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (w i s : Prop) :
    (participant «rava» = true) ∧
    (test «rav-huna» w i s ∧ ¬test «rav-huna» w False s ∧ ¬test «rav-nahman-b-yitzhak» w i s ↔ w ∧ i ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.KavulExplanations

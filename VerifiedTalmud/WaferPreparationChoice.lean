import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 41a:12. Rabbi Meir and Rabbi Yose both accept a soaked wafer but differ over a cooked wafer still intact.
MODEL: Select one preparation and assume an ordinary recognizable wafer in the soaked branch. The intact flag in the cooked branch excludes dissolution.
-/
namespace Talmud.WaferPreparationChoice
open Catalog

def test (v : Person) (b r i : Prop) := (b ∨ r) ∧ ¬(b ∧ r) ∧ (v=«rabbi-meir» ∧ (r ∨ i) ∨ v=«rabbi-yose-b-chalafta» ∧ r)

def attribution12 : List String := ["אמר", "רב", "כהנא", "הא", "מני", "רבי", "יוסי", "היא", "דתניא", "יוצאין", "ברקיק", "השרוי", "ובמבושל", "שלא", "נימוח", "דברי", "ר\"מ", "רבי", "יוסי", "אומר", "יוצאין", "ברקיק", "השרוי", "אבל", "לא", "במבושל", "אע\"פ", "שלא", "נימוח"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution12.drop 0).take 3 = ["אמר", "רב", "כהנא"]) else
  false

theorem criterion (b r i : Prop) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (test «rabbi-meir» b r i ∧ ¬test «rabbi-yose-b-chalafta» b r i ↔ b ∧ ¬r ∧ i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (b r i : Prop) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (test «rabbi-meir» b r i ∧ test «rabbi-meir» b r (¬i) ↔ test «rabbi-yose-b-chalafta» b r i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.WaferPreparationChoice

import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:1. A Levite lashed. His uncle. -/
namespace Talmud.LeviteBurnedForSleeping
open Catalog

def words : List String := ["שלום", "עליך", "ניכר", "שהוא", "ישן", "חובטו", "במקלו", "ורשות", "היתה", "לו", "לשרוף", "את", "כסותו", "והם", "אומרים", "מה", "קול", "בעזרה", "קול", "בן", "לוי", "לוקה", "ובגדיו", "נשרפין", "שישן", "לו", "על", "משמר", "ר'", "אליעזר", "בן", "יעקב", "אומר", "פעם", "אחת", "מצאו", "את", "אחי", "אמי", "ישן", "ושרפו", "את", "כסותו"]

abbrev burned4072 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-middot» then decide ((words.drop 28).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «eliezer-ben-yaakov-middot» = true ∧
     (words.drop 18).take 6 = ["קול", "בן", "לוי", "לוקה", "ובגדיו", "נשרפין"]) ∧
    (burned4072 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «eliezer-ben-yaakov-middot» = true ∧
     (words.drop 28).take 12 = ["ר'", "אליעזר", "בן", "יעקב", "אומר", "פעם", "אחת", "מצאו", "את", "אחי", "אמי", "ישן"]) ∧
    (burned4072 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviteBurnedForSleeping

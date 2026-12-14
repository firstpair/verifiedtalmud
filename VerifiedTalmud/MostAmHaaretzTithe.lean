import VerifiedTalmud.Catalog
/-! 61a:9. Abaye: most of the amei ha’aretz tithe, so helping is not abetting a sinner; once water is added, purity is at stake. The flags mark that majority and the stage after water is added. The flags mark a woman suspect on the Sabbatical Year and a presumption that most tithe. No such presumption protects produce of the Sabbatical Year. -/
namespace Talmud.MostAmHaaretzTithe
open Catalog

def words : List String := ["גמ׳", "מאי", "שנא", "רישא", "ומ\"ש", "סיפא", "אמר", "אביי", "רוב", "עמי", "הארץ", "מעשרין", "הן"]

abbrev mayAssist (mostTithe watered : Bool) := mostTithe && !watered
abbrev mayGrindWith (suspectSheviit mostTithe : Bool) := !suspectSheviit && mostTithe

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["רוב", "עמי", "הארץ", "מעשרין", "הן"]) ∧
    (mayAssist m w = true ↔ m = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 5 = ["מאי", "שנא", "רישא", "ומ\"ש", "סיפא"]) ∧
    (mayGrindWith true m = false ∧ mayGrindWith false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MostAmHaaretzTithe

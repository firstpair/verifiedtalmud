import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:6. The halakha follows Rabbi Eliezer, who permits the mixture once the value of the benefit is cast into the Dead Sea; the second flag marks that disposal.  In that version Abba bar Rav Ḥisda told it to him; the first flag marks the second version. -/
namespace Talmud.ZeeiriRulesWithRabbiEliezer
open Catalog

def words : List String := ["א\"ר", "חייא", "בריה", "דרבה", "בר", "נחמני", "אמר", "רב", "חסדא", "אמר", "זעירי", "הלכה", "כר\"א", "איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "לי", "אבא", "בר", "רב", "חסדא", "הכי", "אמר", "זעירי", "הלכה", "כר\"א"]

abbrev permittedAfterDisposal (followsEliezer benefitToSea : Bool) := followsEliezer && benefitToSea
abbrev heardDirectly (secondVersion hisdaReports : Bool) := hisdaReports && !secondVersion

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 9).take 2 = ["אמר", "זעירי"]) else
  if p = «rav-chisda» then decide ((words.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hiyya-son-of-rabbah-b-nahmani» then decide ((words.drop 1).take 5 = ["חייא", "בריה", "דרבה", "בר", "נחמני"]) else
  if p = «abba-b-rav-hisda» then decide ((words.drop 20).take 4 = ["אבא", "בר", "רב", "חסדא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 2 = ["כר\"א", "איכא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-hiyya-son-of-rabbah-b-nahmani» = true ∧
     participant «abba-b-rav-hisda» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «zeiri» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 3 = ["אמר", "זעירי", "הלכה"]) ∧
    (permittedAfterDisposal true s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (participant «rav-hiyya-son-of-rabbah-b-nahmani» = true ∧
     participant «abba-b-rav-hisda» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «zeiri» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 7 = ["איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "לי"]) ∧
    (heardDirectly true h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ZeeiriRulesWithRabbiEliezer

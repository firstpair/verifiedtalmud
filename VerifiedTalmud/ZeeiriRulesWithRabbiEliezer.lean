import VerifiedTalmud.Catalog
/-! 49b:6. The halakha follows Rabbi Eliezer, who permits the mixture once the value of the benefit is cast into the Dead Sea; the second flag marks that disposal. Rabbi Eliezer is cited by abbreviation; Rav Ḥiyya son of Rabba bar Naḥmani and Abba bar Rav Ḥisda have no catalog entry. In that version Abba bar Rav Ḥisda told it to him; the first flag marks the second version. -/
namespace Talmud.ZeeiriRulesWithRabbiEliezer
open Catalog

def words : List String := ["א\"ר", "חייא", "בריה", "דרבה", "בר", "נחמני", "אמר", "רב", "חסדא", "אמר", "זעירי", "הלכה", "כר\"א", "איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "לי", "אבא", "בר", "רב", "חסדא", "הכי", "אמר", "זעירי", "הלכה", "כר\"א"]

abbrev permittedAfterDisposal (followsEliezer benefitToSea : Bool) := followsEliezer && benefitToSea
abbrev heardDirectly (secondVersion hisdaReports : Bool) := hisdaReports && !secondVersion

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 9).take 2 = ["אמר", "זעירי"]) else
  if p = «rav-chisda» then decide ((words.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 3 = ["אמר", "זעירי", "הלכה"]) ∧
    (permittedAfterDisposal true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 13).take 7 = ["איכא", "דאמרי", "אמר", "רב", "חסדא", "אמר", "לי"]) ∧
    (heardDirectly true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ZeeiriRulesWithRabbiEliezer

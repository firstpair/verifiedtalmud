import VerifiedTalmud.Catalog
/-! 6b:1–3. The flags mark a fit remover, an offering left plain, without oil or frankincense, so that it is not of superior quality, and the supposition that such a plain offering is valid even from unfit hands. Under that supposition it would be valid; the mishna rejects the supposition, so the remover’s fitness decides. The flags mark the word “all” and an explicit “except”. Where the tanna says “all” and does not say “except”, every case is included, here as in the mishna on slaughtered offerings. -/
namespace Talmud.UnfitRemoverForTheSinnersOffering
open Catalog

def paragraph1 : List String := ["שלא", "יהא", "חוטא", "נשכר", "ומפני", "מה", "אינה", "טעונה", "שלא", "יהא", "קרבנו", "מהודר", "סד\"א", "הואיל", "ואמר", "ר\"ש", "שלא", "יהא", "קרבנו", "מהודר", "כי", "קמצי", "לה", "פסולין", "נמי", "תתכשר", "קמ\"ל"]
def paragraph2 : List String := ["אי", "הכי", "התם", "נמי", "ליתני", "אחד", "חטאת", "חלב", "ואחד", "כל", "הזבחים", "שקבלו", "דמן", "זר", "ואונן", "ולימא", "לר\"ש", "אצטריך"]
def paragraph3 : List String := ["אלמא", "כיון", "דתנא", "ליה", "כל", "ולא", "קתני", "חוץ", "כולהו", "משמע", "ה\"נ", "כיון", "דתנא", "כל", "ולא", "קתני", "חוץ", "כולהו", "משמע"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev validHandful (fitRemover plainOffering assumed : Bool) : Bool := fitRemover || (assumed && plainOffering)
abbrev includesAll (saysAll saysExcept : Bool) : Bool := saysAll && !saysExcept

theorem textualCase (p : Bool) :
    ((words.drop 20).take 6 = ["כי", "קמצי", "לה", "פסולין", "נמי", "תתכשר"]) ∧
    (validHandful false true true = true ∧ validHandful false p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    ((words.drop 46).take 9 = ["כיון", "דתנא", "ליה", "כל", "ולא", "קתני", "חוץ", "כולהו", "משמע"]) ∧
    (includesAll a false = a ∧ includesAll a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UnfitRemoverForTheSinnersOffering

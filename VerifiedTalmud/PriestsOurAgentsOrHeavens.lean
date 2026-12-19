import VerifiedTalmud.Catalog
/-! 35b:1–2. Not scripture. Whose agents. -/
namespace Talmud.PriestsOurAgentsOrHeavens
open Catalog

def paragraph1 : List String := ["מתני׳", "ותורם", "את", "תרומתו", "ומעשרותיו", "לדעתו", "ומקריב", "עליו", "קיני", "זבין", "קיני", "זבות", "קיני", "יולדות", "חטאות", "ואשמות", "ומלמדו", "מדרש", "הלכות", "ואגדות", "אבל", "לא", "ילמדנו", "מקרא", "אבל", "מלמד", "הוא", "את", "בניו", "ואת", "בנותיו", "מקרא"]
def paragraph2 : List String := ["גמ׳", "איבעיא", "להו", "הני", "כהני", "שלוחי", "דידן", "הוו", "או", "שלוחי", "דשמיא", "למאי", "נפקא", "מינה", "למודר", "הנאה", "אי", "אמרת", "דשלוחי", "דידן", "הוו", "הא", "מהני", "ליה", "ואסור", "ואי", "אמרת", "שלוחי", "דשמיא", "שרי", "מאי"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked5624 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 8 = ["ומלמדו", "מדרש", "הלכות", "ואגדות", "אבל", "לא", "ילמדנו", "מקרא"]) ∧
    (asked5624 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 8 = ["הני", "כהני", "שלוחי", "דידן", "הוו", "או", "שלוחי", "דשמיא"]) ∧
    (asked5624 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestsOurAgentsOrHeavens

import VerifiedTalmud.Catalog
/-! 140a:10. Rav Naḥman bar Yitzḥak says the word “kosher” excludes birds of an idolatrous city. The first flag marks a kosher species, the second a bird from such a city; a kosher bird from the city is unfit, one from elsewhere is fit. The Torah would not command sending away a bird whose use is forbidden, so the exclusion concerns slaughter: a bird of the idolatrous city is unfit for the rite whatever its species. -/
namespace Talmud.BirdsOfTheIdolatrousCity
open Catalog

def words : List String := ["אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "למעוטי", "צפורי", "עיר", "הנדחת", "למאי", "אי", "לשילוח", "לא", "אמרה", "תורה", "שלח", "לתקלה", "אלא", "לשחיטה"]

abbrev fit (kosher idolCity : Bool) : Bool := kosher && !idolCity

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 6).take 4 = ["למעוטי", "צפורי", "עיר", "הנדחת"]) ∧
    (fit true true = false ∧ fit true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 5 = ["לא", "אמרה", "תורה", "שלח", "לתקלה"]) ∧
    (fit k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BirdsOfTheIdolatrousCity

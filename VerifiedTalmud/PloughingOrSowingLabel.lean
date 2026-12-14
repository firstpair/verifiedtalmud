import VerifiedTalmud.Catalog
/-! 2b:4–5. The flags ask whether the act counts as ploughing and as sowing. Rabba classes it by loosening the soil and Rav Yosef by growing produce. The same two flags are used. -/
namespace Talmud.PloughingOrSowingLabel
open Catalog

def paragraph4 : List String := ["אמר", "רבה", "כוותי", "דידי", "מסתברא", "מה", "דרכו", "של", "חורש", "לרפויי", "ארעא", "האי", "נמי", "מרפויי", "ארעא", "אמר", "רב", "יוסף", "כוותי", "דידי", "מסתברא", "מה", "דרכו", "של", "זורע", "לצמוחי", "פירא", "הכא", "נמי", "מצמח", "פירא"]
def paragraph5 : List String := ["אמר", "ליה", "אביי", "לרבה", "לדידך", "קשיא", "ולרב", "יוסף", "קשיא", "לדידך", "קשיא", "משום", "חורש", "אין", "משום", "זורע", "לא", "לרב", "יוסף", "קשיא", "משום", "זורע", "אין", "משום", "חורש", "לא"]

def words : List String := paragraph4 ++ paragraph5
abbrev rabbaLabel (ploughing sowing : Bool) := ploughing
abbrev yosefLabel (ploughing sowing : Bool) := sowing

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 33).take 1 = ["אביי"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["מה", "דרכו", "של", "חורש", "לרפויי", "ארעא"] ∧
     (words.drop 21).take 6 = ["מה", "דרכו", "של", "זורע", "לצמוחי", "פירא"]) ∧
    (rabbaLabel p s = yosefLabel p s ↔ p = s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 6 = ["משום", "חורש", "אין", "משום", "זורע", "לא"]) ∧
    (rabbaLabel p s = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.PloughingOrSowingLabel

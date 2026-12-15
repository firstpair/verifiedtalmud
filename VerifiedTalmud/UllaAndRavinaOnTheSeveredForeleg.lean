import VerifiedTalmud.Catalog
/-! 73a:4–5. The flags mark foods attached to each other and their being regarded as separate. Even for the Rabbis, attached foods count as separate pieces that touch, so impurity passes between them. The flags mark Ulla’s explanation and the mishna’s parallel wording. For Ulla “cut” is essential; for Ravina it is said only because the first clause said it. -/
namespace Talmud.UllaAndRavinaOnTheSeveredForeleg
open Catalog

def paragraph4 : List String := ["אפילו", "תימא", "רבנן", "חבורי", "אוכלין", "כמאן", "דמפרתי", "דמי", "ונגיעי", "בהדדי"]
def paragraph5 : List String := ["בשלמא", "לעולא", "היינו", "דקתני", "חתכה", "אלא", "לרבינא", "מאי", "חתכה", "איידי", "דתנא", "רישא", "חתכה", "תנא", "נמי", "סיפא", "חתכה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev touchingFoods (attached regardedSeparate : Bool) := attached && regardedSeparate
abbrev explainsCut (ullaView parallelStyle : Bool) := ullaView || parallelStyle

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 11).take 1 = ["לעולא"]) else
  if p = «ravina-(i)» then decide ((words.drop 16).take 1 = ["לרבינא"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 7 = ["חבורי", "אוכלין", "כמאן", "דמפרתי", "דמי", "ונגיעי", "בהדדי"]) ∧
    (touchingFoods true true = true ∧ touchingFoods a false = false ∧ touchingFoods false r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 7 = ["איידי", "דתנא", "רישא", "חתכה", "תנא", "נמי", "סיפא"]) ∧
    (explainsCut true p = true ∧ explainsCut false true = true ∧ explainsCut false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UllaAndRavinaOnTheSeveredForeleg

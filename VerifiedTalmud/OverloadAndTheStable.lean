import VerifiedTalmud.Catalog
/-! 32a:9–10. The second flag marks a load beyond what the animal can bear. The flags record that the stable leads the animal astray and that it secures it. Rava infers that neither holds. -/
namespace Talmud.OverloadAndTheStable
open Catalog

def paragraph9 : List String := ["רבי", "יוסי", "הגלילי", "אומר", "אם", "היה", "עליו", "יתר", "על", "משאו", "אין", "זקוק", "לו", "שנאמר", "תחת", "משאו", "משאוי", "שיכול", "לעמוד", "בו:"]
def paragraph10 : List String := ["גמ׳", "אמר", "רבא", "רפת", "שאמרו", "אינה", "מתעה", "ואינה", "משמרת", "אינה", "מתעה", "מדקתני", "אינו", "חייב", "בה", "ואינה", "משמרת", "מדאיצטריך", "למיתני", "אינו", "חייב", "בה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustHelp (underBurden excess : Bool) := underBurden && !excess
abbrev stableOfMishna (misleads guards : Bool) := !misleads && !guards

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (u e : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 9 = ["אם", "היה", "עליו", "יתר", "על", "משאו", "אין", "זקוק", "לו"]) ∧
    (mustHelp u e = true ↔ u = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases e <;> decide

theorem consequence (m g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 6 = ["רפת", "שאמרו", "אינה", "מתעה", "ואינה", "משמרת"]) ∧
    (stableOfMishna m g = true ↔ m = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

end Talmud.OverloadAndTheStable

import VerifiedTalmud.Catalog
/-! 3b:17–18. The first paragraph names Rabba with a final he and the second Rava with a final alef. The repeated negative formula introduces different reasons. The first premise treats manifestly wrong intent as disqualifying. The second accepts the inference of a single law from the verse. Rava’s critics deny that inference. -/
namespace Talmud.TwoRejectedReadingsOfIntent
open Catalog

def paragraph17 : List String := ["כולהו", "כרבה", "לא", "אמרי", "דאדרבה", "מחשבה", "דמנכרא", "פסל", "רחמנא"]
def paragraph18 : List String := ["כרבא", "לא", "אמרי", "וזאת", "תורת", "לא", "משמע", "להו"]

def words : List String := paragraph17 ++ paragraph18
abbrev voices := [«rabbah-b-nachmani»,«rava»]
abbrev rejects (rabba visible acceptsUnity : Bool) := if rabba then visible else !acceptsUnity

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["כרבה"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["כרבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["כולהו", "כרבה", "לא", "אמרי"] ∧
     (words.drop 9).take 3 = ["כרבא", "לא", "אמרי"]) ∧
    (voices.Nodup ∧ (paragraph17.drop 1).take 3 = ["כרבה","לא","אמרי"] ∧ paragraph18.take 3 = ["כרבא","לא","אמרי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["דאדרבה", "מחשבה", "דמנכרא", "פסל", "רחמנא"] ∧
     (words.drop 12).take 5 = ["וזאת", "תורת", "לא", "משמע", "להו"]) ∧
    ((rejects true v u = true ∧ rejects false v u = true) ↔ v = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases u <;> decide

end Talmud.TwoRejectedReadingsOfIntent

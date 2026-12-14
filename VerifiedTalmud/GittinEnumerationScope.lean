import VerifiedTalmud.Catalog
/-! 9b:10–12. Model a proposed additional item. Rabbah counts the intention requirement under an existing heading. Compare this with treating it as separate under Rava, while excluding biblical disqualifications in either count. The objection from a document attached to the ground is met by restricting the list. Test that filter with both values of the inclusion flag. -/
namespace Talmud.GittinEnumerationScope
open Catalog

def paragraph10 : List String := ["והאיכא", "לשמה"]
def paragraph11 : List String := ["בשלמא", "לרבה", "היינו", "מוליך", "ומביא", "אלא", "לרבא", "קשיא"]
def paragraph12 : List String := ["ותו", "בין", "לרבה", "בין", "לרבא", "האיכא", "מחובר", "כי", "קתני", "פסולא", "דרבנן", "דאורייתא", "לא", "קתני"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev additional (already biblical : Bool) := !already && !biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["לרבא"]) else
  false

theorem textualCase (biblical : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["בשלמא", "לרבה", "היינו", "מוליך", "ומביא", "אלא", "לרבא", "קשיא"] ∧
     (words.drop 17).take 7 = ["כי", "קתני", "פסולא", "דרבנן", "דאורייתא", "לא", "קתני"]) ∧
    (additional true biblical ≠ additional false biblical ↔ biblical = false) := by
  refine ⟨by decide, ?_⟩
  cases biblical <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["בין", "לרבה", "בין", "לרבא", "האיכא", "מחובר"]) ∧
    ((additional true b = false ∧ additional false b = false) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GittinEnumerationScope

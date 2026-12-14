import VerifiedTalmud.Catalog
/-! 73a:2–3. Record the attribution in this line. Record the two named here. Their reason is a decree lest people say a bill of divorce can take effect after death. -/
namespace Talmud.GiftAfterChangeOfIllness
open Catalog

def paragraph2 : List String := ["שמעת", "מינה", "שכיב", "מרע", "שניתק", "מחולי", "לחולי", "מתנתו", "מתנה", "אין", "דאמר", "רבי", "אלעזר", "משמיה", "דרב", "שכיב", "מרע", "שניתק", "מחולי", "לחולי", "מתנתו", "מתנה"]
def paragraph3 : List String := ["רבה", "ורבא", "לא", "סבירא", "להו", "הא", "דרב", "הונא", "גזירה", "שמא", "יאמרו", "יש", "גט", "לאחר", "מיתה"]

def words : List String := paragraph2 ++ paragraph3
abbrev source (p : Person) : Option Person := if p = «rabbi-elazar-b-pedat» then some «rav» else none
abbrev rejects (p : Person) : Bool := decide (p = «rabbah-b-nachmani») || decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["אלעזר"]) else
  if p = «rav» then decide ((words.drop 13).take 2 = ["משמיה", "דרב"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["ורבא"]) else
  if p = «rav-huna» then decide ((words.drop 29).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 10).take 12 = ["דאמר", "רבי", "אלעזר", "משמיה", "דרב", "שכיב", "מרע", "שניתק", "מחולי", "לחולי", "מתנתו", "מתנה"]) ∧
    (source «rabbi-elazar-b-pedat» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 8 = ["רבה", "ורבא", "לא", "סבירא", "להו", "הא", "דרב", "הונא"]) ∧
    (rejects «rabbah-b-nachmani» = true ∧ rejects «rava» = true ∧ rejects «rav-huna» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftAfterChangeOfIllness

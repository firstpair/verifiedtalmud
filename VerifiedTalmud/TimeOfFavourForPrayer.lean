import VerifiedTalmud.Catalog
/-! 8a:2–3. The flags mark that one prays and that it is a time of favour. “In an acceptable time I have answered you” promises an answer with both. The flags mark that the prayer is communal and that it is offered. “God is mighty and does not despise” applies with both. -/
namespace Talmud.TimeOfFavourForPrayer
open Catalog

def paragraph2 : List String := ["ר'", "יוסי", "ברבי", "חנינא", "אמר", "מהכא", "(ישעיהו", "מט,", "ח)", "כה", "אמר", "ה'", "בעת", "רצון", "עניתיך"]
def paragraph3 : List String := ["ר'", "אחא", "ברבי", "חנינא", "אמר", "מהכא", "(איוב", "לו,", "ה)", "הן", "אל", "כביר", "ולא", "ימאס", "וכתיב", "(תהלים", "נה,", "יט)", "פדה", "בשלום", "נפשי", "מקרב", "לי", "כי", "ברבים", "היו", "עמדי"]

def words : List String := paragraph2 ++ paragraph3
abbrev answered (prays favourableTime : Bool) : Bool := prays && favourableTime
abbrev notRejected (communal prays : Bool) : Bool := communal && prays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 16).take 3 = ["אחא", "ברבי", "חנינא"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 12).take 3 = ["בעת", "רצון", "עניתיך"]) ∧
    (answered p f = true ↔ p = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 24).take 5 = ["הן", "אל", "כביר", "ולא", "ימאס"]) ∧
    (notRejected c p = true ↔ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.TimeOfFavourForPrayer

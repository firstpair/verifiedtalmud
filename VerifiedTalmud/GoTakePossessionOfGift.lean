import VerifiedTalmud.Catalog
/-! 53a:1–2. The flags mark the seller’s presence and his words “go, take possession and acquire”. A giver gives generously. Shmuel disagrees and argues from the case of a sale. -/
namespace Talmud.GoTakePossessionOfGift
open Catalog

def paragraph1 : List String := ["שלא", "בפניו", "צריך", "למימר", "ליה", "לך", "חזק", "וקני"]
def paragraph2 : List String := ["בעי", "רב", "מתנה", "היאך", "אמר", "שמואל", "מאי", "תבעי", "ליה", "לאבא", "השתא", "ומה", "מכר", "דקא", "יהיב", "ליה", "זוזי", "אי", "א\"ל", "לך", "חזק", "וקני", "אין", "אי", "לא", "לא", "מתנה", "לא", "כל", "שכן", "ורב", "סבר", "מאן", "דיהיב", "מתנה", "בעין", "יפה", "יהיב"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquires (present told : Bool) := present || told
abbrev giftAcquires (told generous : Bool) := told || generous

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 10).take 1 = ["מתנה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 38).take 2 = ["ורב", "סבר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["צריך", "למימר", "ליה", "לך", "חזק", "וקני"]) ∧
    (acquires false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 3 = ["בעין", "יפה", "יהיב"]) ∧
    (giftAcquires false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GoTakePossessionOfGift

import VerifiedTalmud.Catalog
/-! 24a:16–17. A field already sold goes out in the Jubilee, so one not yet sold cannot be sold then. Rav Yosef grants this argument for Shmuel’s dispute with Rav about sale. The flag records redemption before the Jubilee. -/
namespace Talmud.FieldUnsoldAtJubilee
open Catalog

def paragraph16 : List String := ["מתקיף", "לה", "רב", "יוסף", "בשלמא", "לענין", "מכירה", "דפליג", "שמואל", "עליה", "דרב", "איכא", "למימר", "קל", "וחומר", "ומה", "מכורה", "כבר", "יוצאה", "עכשיו", "שאינה", "מכורה", "אינו", "דין", "שלא", "תימכר"]
def paragraph17 : List String := ["אלא", "הכא", "מי", "איכא", "למימר", "ק\"ו", "והא", "תנן", "הגיע", "יובל", "ולא", "נגאלה", "כהנים", "נכנסין", "לתוכה", "ונותנין", "דמיה", "דברי", "רבי", "יהודה"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayBeSold (soldFieldGoesOut : Bool) := !soldFieldGoesOut
abbrev priestsPay (redeemed : Bool) := !redeemed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["דרב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 11 = ["ומה", "מכורה", "כבר", "יוצאה", "עכשיו", "שאינה", "מכורה", "אינו", "דין", "שלא", "תימכר"]) ∧
    (mayBeSold true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 9 = ["הגיע", "יובל", "ולא", "נגאלה", "כהנים", "נכנסין", "לתוכה", "ונותנין", "דמיה"]) ∧
    (priestsPay r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FieldUnsoldAtJubilee

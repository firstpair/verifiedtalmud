import VerifiedTalmud.Catalog
/-! 59b:4–6. The flags record blood inside the basin and blood on its rim. Blood that came after the stream ended would be on the rim. Count the ruling of Shmuel and the ruling Rabbi Abba gave to Kala as one each. -/
namespace Talmud.BloodInTheBasin
open Catalog

def paragraph4 : List String := ["אמר", "שמואל", "במזנקת", "מזנקת", "נמי", "דלמא", "בתר", "דתמו", "מיא", "אתא", "דם"]
def paragraph5 : List String := ["אמר", "ר'", "אבא", "ביושבת", "על", "שפת", "הספל", "ומזנקת", "בתוך", "הספל", "ונמצא", "דם", "בתוך", "הספל", "דאם", "איתא", "דבתר", "דתמו", "מיא", "אתא", "על", "שפת", "הספל", "איבעי", "ליה", "לאשתכוחי"]
def paragraph6 : List String := ["אמר", "שמואל", "ואמרי", "לה", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "יוסי", "וכן", "אורי", "ליה", "רבי", "אבא", "לקלא", "הלכה", "כרבי", "יוסי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fromStream (foundInside foundOnRim : Bool) := foundInside && !foundOnRim

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אמר", "שמואל", "במזנקת"]) else
  if p = «rabbi-abba» then decide ((words.drop 51).take 4 = ["ליה", "רבי", "אבא", "לקלא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 41).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 55).take 3 = ["הלכה", "כרבי", "יוסי"]) else
  false

theorem textualCase (i r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 11 = ["ביושבת", "על", "שפת", "הספל", "ומזנקת", "בתוך", "הספל", "ונמצא", "דם", "בתוך", "הספל"]) ∧
    (fromStream i r = true ↔ i = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

theorem consequence (s a : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 49).take 9 = ["וכן", "אורי", "ליה", "רבי", "אבא", "לקלא", "הלכה", "כרבי", "יוסי"]) ∧
    (s = 1 → a = 1 → s + a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BloodInTheBasin

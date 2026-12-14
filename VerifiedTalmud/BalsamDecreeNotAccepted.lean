import VerifiedTalmud.Catalog
/-! 62b:7–8. The second flag marks that the Sages agreed, which they did not. Rabbi Ami and Rabbi Asi give one each; the text does not say which is whose. -/
namespace Talmud.BalsamDecreeNotAccepted
open Catalog

def paragraph7 : List String := ["מתיב", "רב", "יוסף", "אף", "על", "פלייטון", "גזר", "רבי", "יהודה", "בן", "בבא", "ולא", "הודו", "לו", "ואי", "אמרת", "משום", "תענוג", "אמאי", "לא", "הודו", "לו"]
def paragraph8 : List String := ["אמר", "ליה", "אביי", "ולטעמיך", "הא", "דכתיב", "(עמוס", "ו,", "ו)", "השותים", "במזרקי", "יין", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "קנישקנין", "וחד", "אמר", "שמזרקין", "כוסותיהן", "זה", "לזה", "הכא", "נמי", "דאסיר", "והא", "רבה", "בר", "רב", "הונא", "איקלע", "לבי", "ריש", "גלותא", "ושתה", "בקנישקנין", "ולא", "אמר", "ליה", "ולא", "מידי"]

def words : List String := paragraph7 ++ paragraph8
abbrev inForce (decreed agreed : Bool) := decreed && agreed

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 7).take 4 = ["רבי", "יהודה", "בן", "בבא"]) else
  if p = «abaye» then decide ((words.drop 24).take 1 = ["אביי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 35).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 37).take 1 = ["אסי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 51).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 6).take 8 = ["גזר", "רבי", "יהודה", "בן", "בבא", "ולא", "הודו", "לו"]) ∧
    (inForce d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 38).take 9 = ["חד", "אמר", "קנישקנין", "וחד", "אמר", "שמזרקין", "כוסותיהן", "זה", "לזה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BalsamDecreeNotAccepted

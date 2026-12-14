import VerifiedTalmud.Catalog
/-! 21a:5–7. The flags mark living there without the owner’s knowledge and renting it from the townspeople. Without knowledge he owes nothing; one who rented from the town pays owners who turn up. The flags mark the house being occupied and an empty house decaying. Living there helps the owner, as the verse “and the gate is stricken unto ruin” shows; Mar bar Rav Ashi and Rav Yosef confirm it. -/
namespace Talmud.RentFreeInAnEmptyHouse
open Catalog

def paragraph5 : List String := ["אתמר", "נמי", "א\"ר", "חייא", "בר", "אבין", "אמר", "רב", "ואמרי", "לה", "אמר", "ר'", "חייא", "בר", "אבין", "אמר", "רב", "הונא", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "אינו", "צריך", "להעלות", "לו", "שכר", "והשוכר", "בית", "מבני", "העיר", "מעלה", "שכר", "לבעלים", "בעלים", "מאי", "עבידתייהו", "הכי", "קאמר", "נמצאו", "לו", "בעלים", "מעלין", "להן", "שכר"]
def paragraph6 : List String := ["תרתי", "הא", "דקיימא", "לאגרא", "הא", "דלא", "קיימא", "לאגרא"]
def paragraph7 : List String := ["אמר", "רב", "סחורה", "אמר", "רב", "הונא", "אמר", "רב", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "אין", "צריך", "להעלות", "לו", "שכר", "משום", "שנאמר", "(ישעיהו", "כד,", "יב)", "ושאיה", "יוכת", "שער", "אמר", "מר", "בר", "רב", "אשי", "לדידי", "חזי", "ליה", "ומנגח", "כי", "תורא", "רב", "יוסף", "אמר", "ביתא", "מיתבא", "יתיב"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev owesRent (withoutKnowledge rentedFromTown : Bool) : Bool := !withoutKnowledge || rentedFromTown
abbrev helpsOwner (occupied emptyDecays : Bool) : Bool := occupied && emptyDecays

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 3).take 6 = ["חייא", "בר", "אבין", "אמר", "רב", "ואמרי"]) else
  if p = «rav-huna» then decide ((words.drop 15).take 4 = ["אמר", "רב", "הונא", "הדר"]) else
  if p = «rav-sechorah» then decide ((words.drop 54).take 3 = ["אמר", "רב", "סחורה"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 80).take 5 = ["אמר", "מר", "בר", "רב", "אשי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 91).take 4 = ["רב", "יוסף", "אמר", "ביתא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sechorah» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 11 = ["הדר", "בחצר", "חבירו", "שלא", "מדעתו", "אינו", "צריך", "להעלות", "לו", "שכר", "והשוכר"]) ∧
    (owesRent true false = false ∧ owesRent w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o e : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sechorah» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 77).take 3 = ["ושאיה", "יוכת", "שער"]) ∧
    (helpsOwner o e = true ↔ o = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

end Talmud.RentFreeInAnEmptyHouse

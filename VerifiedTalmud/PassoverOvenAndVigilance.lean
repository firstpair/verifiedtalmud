import VerifiedTalmud.Catalog
/-! 103a:19. The Paschal offering is put into the oven just before nightfall outside the Temple. With no further distinction the modeled concern about tending the coals would apply. Rav Yosef at 103a:20 points to the group’s vigilance. In this particular explanation location alone therefore need not trigger a decree. -/
namespace Talmud.PassoverOvenAndVigilance
open Catalog

def words : List String := ["איתיביה", "משלשלין", "את", "הפסח", "לתנור", "עם", "חשיכה", "והא", "הכא", "דשבות", "דמקדש", "במדינה", "ולא", "גזרינן", "שמא", "יחתה", "בגחלים"]

def context103ap17 : List String := ["יתיב", "אביי", "וקאמר", "להא", "שמעתא", "איתיביה", "רב", "ספרא", "לאביי", "היה", "קורא", "בספר", "על", "האסקופה", "ונתגלגל", "הספר", "מידו", "גוללו", "אצלו", "והא", "הכא", "דשבות", "דמקדש", "במדינה", "הוא", "ולא", "גזרי'", "דילמא", "נפיל", "ואתי", "לאיתויי"]
def context103ap20 : List String := ["אישתיק", "כי", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "הכי", "אמר", "לי", "רב", "ספרא", "אמר", "ליה", "מאי", "טעמא", "לא", "תשני", "ליה", "בני", "חבורה", "זריזין", "הן"]
def stirringConcern (outside vigilant : Bool) := outside && !vigilant
def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((context103ap17.drop 6).take 2 = ["רב", "ספרא"]) else
  if p = «abaye» then decide ((context103ap17.drop 8).take 1 = ["לאביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context103ap20.drop 4).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 6 = ["משלשלין", "את", "הפסח", "לתנור", "עם", "חשיכה"] ∧
     (words.drop 9).take 3 = ["דשבות", "דמקדש", "במדינה"]) ∧
    (((context103ap20.drop 19).take 4 = ["בני", "חבורה", "זריזין", "הן"]) ∧ (stirringConcern true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (vigilant : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 5 = ["ולא", "גזרינן", "שמא", "יחתה", "בגחלים"]) ∧
    (((context103ap20.drop 19).take 4 = ["בני", "חבורה", "זריזין", "הן"]) ∧ (stirringConcern true vigilant = false ↔ vigilant = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases vigilant <;> decide

end Talmud.PassoverOvenAndVigilance

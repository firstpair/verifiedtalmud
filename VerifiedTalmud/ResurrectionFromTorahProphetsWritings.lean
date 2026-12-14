import VerifiedTalmud.Catalog
/-! 90b:8–10. From the Torah, the Prophets and the Writings, one source each. “Will rise” may belong to the people, who will go astray, not to Moses; the second flag marks that reading, which defeats the proof. -/
namespace Talmud.ResurrectionFromTorahProphetsWritings
open Catalog

def paragraph8 : List String := ["(צד\"ק", "ג\"ם", "גש\"ם", "ק\"ם", "סימן):", "שאלו", "מינין", "את", "רבן", "גמליאל", "מניין", "שהקדוש", "ברוך", "הוא", "מחיה", "מתים", "אמר", "להם", "מן", "התורה", "ומן", "הנביאים", "ומן", "הכתובים", "ולא", "קיבלו", "ממנו"]
def paragraph9 : List String := ["מן", "התורה", "דכתיב", "(דברים", "לא,", "טז)", "ויאמר", "ה'", "אל", "משה", "הנך", "שוכב", "עם", "אבותיך", "וקם", "אמרו", "לו", "ודילמא", "וקם", "העם", "הזה", "וזנה"]
def paragraph10 : List String := ["מן", "הנביאים", "דכתיב", "(ישעיהו", "כו,", "יט)", "יחיו", "מתיך", "נבלתי", "יקומון", "הקיצו", "ורננו", "שוכני", "עפר", "כי", "טל", "אורות", "טלך", "וארץ", "רפאים", "תפיל", "ודילמא", "מתים", "שהחיה", "יחזקאל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev proves (riseOfMoses riseOfPeople : Bool) := riseOfMoses && !riseOfPeople

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 7).take 3 = ["את", "רבן", "גמליאל"]) else
  if p = «moses» then decide ((words.drop 35).take 2 = ["אל", "משה"]) else
  if p = «ezekiel» then decide ((words.drop 73).take 1 = ["יחזקאל"]) else
  false

theorem textualCase (torah prophets writings : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «moses» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 18).take 6 = ["מן", "התורה", "ומן", "הנביאים", "ומן", "הכתובים"]) ∧
    (torah = 1 → prophets = 1 → writings = 1 → torah + prophets + writings = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «moses» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 44).take 5 = ["ודילמא", "וקם", "העם", "הזה", "וזנה"]) ∧
    (proves m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ResurrectionFromTorahProphetsWritings

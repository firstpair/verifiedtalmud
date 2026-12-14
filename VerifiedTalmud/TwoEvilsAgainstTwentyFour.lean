import VerifiedTalmud.Catalog
/-! 5a:11–14. God will not enter heavenly Jerusalem until He enters earthly Jerusalem. The first flag says the earthly city has been entered, the second that a heavenly Jerusalem exists, as “built as a city joined together” shows. Ezekiel lists twenty-four sins; were only two committed and the rest forgiven? Rabbi Yoḥanan answers that idolatry weighs as much as the others. The count of twenty-four is the passage’s number. -/
namespace Talmud.TwoEvilsAgainstTwentyFour
open Catalog

def paragraph11 : List String := ["וא\"ל", "רב", "נחמן", "לר'", "יצחק", "מאי", "דכתיב", "(הושע", "יא,", "ט)", "בקרבך", "קדוש", "ולא", "אבוא", "בעיר", "משום", "דבקרבך", "קדוש", "לא", "אבוא", "בעיר", "א\"ל", "הכי", "א\"ר", "יוחנן", "אמר", "הקב\"ה", "לא", "אבוא", "בירושלים", "של", "מעלה", "עד", "שאבוא", "לירושלים", "של", "מטה"]
def paragraph12 : List String := ["ומי", "איכא", "ירושלים", "למעלה", "אין", "דכתיב", "(תהלים", "קכב,", "ג)", "ירושלם", "הבנויה", "כעיר", "שחוברה", "לה", "יחדיו"]
def paragraph13 : List String := ["וא\"ל", "רב", "נחמן", "לר'", "יצחק", "מאי", "דכתיב", "(ירמיהו", "י,", "ח)", "ובאחת", "יבערו", "ויכסלו", "מוסר", "הבלים", "עץ", "הוא", "א\"ל", "הכי", "א\"ר", "יוחנן", "אחת", "היא", "שמבערת", "רשעים", "בגיהנם", "מאי", "היא", "ע\"ז", "כתיב", "הכא", "מוסר", "הבלים", "עץ", "הוא", "וכתיב", "התם", "(ירמיהו", "י,", "טו)", "הבל", "המה", "מעשה", "תעתועים"]
def paragraph14 : List String := ["וא\"ל", "רב", "נחמן", "לר'", "יצחק", "מ\"ד", "(ירמיהו", "ב,", "יג)", "כי", "שתים", "רעות", "עשה", "עמי", "תרתין", "הוא", "דהוו", "עשרין", "וארבע", "שביקא", "להו", "א\"ל", "הכי", "א\"ר", "יוחנן", "אחת", "שהיא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev entersAbove (lowerEntered upperExists : Bool) : Bool := lowerEntered && upperExists
abbrev counted (major others : Nat) : Nat := major * others

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 8 = ["וא\"ל", "רב", "נחמן", "לר'", "יצחק", "מאי", "דכתיב", "(הושע"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 3).take 5 = ["לר'", "יצחק", "מאי", "דכתיב", "(הושע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 6 = ["א\"ל", "הכי", "א\"ר", "יוחנן", "אמר", "הקב\"ה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 8 = ["לא", "אבוא", "בירושלים", "של", "מעלה", "עד", "שאבוא", "לירושלים"]) ∧
    (entersAbove false u = false ∧ entersAbove true true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 110).take 7 = ["תרתין", "הוא", "דהוו", "עשרין", "וארבע", "שביקא", "להו"]) ∧
    (counted 1 24 = 24 ∧ counted 2 24 = 48) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoEvilsAgainstTwentyFour

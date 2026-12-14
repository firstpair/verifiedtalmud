import VerifiedTalmud.Catalog
/-! 17a:12–17. If it bears the court’s validation and is dated that day, it is returned. Flags: validated; dated the day it was found. Rabbi Asi is rabbi-assi, the Amora who asks Rabbi Zeira’s question back. He did not say people never repay the same day, only that it is uncommon; so payment on the day it is dated is not feared. -/
namespace Talmud.FoundDocumentValidatedThatDay
open Catalog

def paragraph12 : List String := ["א\"ר", "אסי", "א\"ר", "יוחנן", "המוצא", "שטר", "חוב", "בשוק", "וכתוב", "בו", "הנפק", "וכתוב", "בו", "זמנו", "בו", "ביום", "יחזירו", "לבעלים"]
def paragraph13 : List String := ["אי", "משום", "כתב", "ללות", "ולא", "לוה", "הא", "כתוב", "בו", "הנפק", "אי", "משום", "פרעון", "לפריעה", "בת", "יומא", "לא", "חיישינן"]
def paragraph14 : List String := ["א\"ל", "ר'", "זירא", "לר'", "אסי", "מי", "א\"ר", "יוחנן", "הכי", "הא", "את", "הוא", "דאמרת", "משמיה", "דר'", "יוחנן", "שטר", "שלוה", "בו", "ופרעו", "אינו", "חוזר", "ולוה", "בו", "שכבר", "נמחל", "שיעבודו"]
def paragraph15 : List String := ["אימת", "אילימא", "למחר", "וליומא", "חרא", "מאי", "אריא", "שכבר", "נמחל", "שעבודו", "תיפוק", "ליה", "דהוה", "ליה", "מוקדם", "ותנן", "שטרי", "חוב", "המוקדמין", "פסולין"]
def paragraph16 : List String := ["אלא", "לאו", "ביומיה", "אלמא", "פרעי", "אינשי", "ביומיה"]
def paragraph17 : List String := ["א\"ל", "מי", "קא", "אמינא", "דלא", "פרעי", "כלל", "דלא", "שכיחי", "אינשי", "דפרעי", "ביומיה", "קא", "אמינא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev returnDoc (validated sameDay : Bool) := validated && sameDay
abbrev worryPaid (sameDay common : Bool) := !sameDay || common

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 2 = ["א\"ר", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 37).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 14 = ["המוצא", "שטר", "חוב", "בשוק", "וכתוב", "בו", "הנפק", "וכתוב", "בו", "זמנו", "בו", "ביום", "יחזירו", "לבעלים"]) ∧
    (returnDoc true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 97).take 7 = ["דלא", "שכיחי", "אינשי", "דפרעי", "ביומיה", "קא", "אמינא"]) ∧
    (worryPaid true false = false ∧ worryPaid false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FoundDocumentValidatedThatDay

import VerifiedTalmud.Catalog
/-! 11b:1–2. Assume the date attached to Joseph and the shared burden language. The argument also requires permission to transfer the date by analogy. Track the date of the source event independently of the shared wording. Without that premise this route gives no date. -/
namespace Talmud.JosephAndTheBurdenAnalogy
open Catalog

def paragraph1 : List String := ["עדות", "ביהוסף", "שמו", "בצאתו", "וגו'"]
def paragraph2 : List String := ["בר\"ה", "בטלה", "עבודה", "מאבותינו", "במצרי'", "כתיב", "הכא", "(שמות", "ו,", "ו)", "והוצאתי", "אתכם", "מתחת", "סבלות", "מצרים", "וכתיב", "התם", "(תהלים", "פא,", "ז)", "הסירותי", "מסבל", "שכמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev applies (dateKnown shared transfer : Bool) := dateKnown && shared && transfer

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 1).take 1 = ["ביהוסף"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «joseph» = true ∧
     (words.drop 0).take 4 = ["עדות", "ביהוסף", "שמו", "בצאתו"] ∧
     (words.drop 5).take 4 = ["בר\"ה", "בטלה", "עבודה", "מאבותינו"]) ∧
    (applies true true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «joseph» = true ∧
     (words.drop 17).take 3 = ["מתחת", "סבלות", "מצרים"] ∧
     (words.drop 25).take 3 = ["הסירותי", "מסבל", "שכמו"]) ∧
    (applies false true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JosephAndTheBurdenAnalogy

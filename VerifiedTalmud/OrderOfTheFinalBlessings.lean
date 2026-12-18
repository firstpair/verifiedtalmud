import VerifiedTalmud.Catalog
/-! 18a:2–7. Leviticus 9:22: Aaron blessed the people after he came down from sacrificing. The blessing of the Holy One is peace (Psalms 29:11). -/
namespace Talmud.OrderOfTheFinalBlessings
open Catalog

def paragraph2 : List String := ["וכיון", "שבאת", "תפלה", "באת", "עבודה", "שנאמר", "עולותיהם", "וזבחיהם", "לרצון", "על", "מזבחי", "וכיון", "שבאת", "עבודה", "באתה", "תודה", "שנאמר", "(תהלים", "נ,", "כג)", "זובח", "תודה", "יכבדנני"]
def paragraph3 : List String := ["ומה", "ראו", "לומר", "ברכת", "כהנים", "אחר", "הודאה", "דכתיב", "(ויקרא", "ט,", "כב)", "וישא", "אהרן", "את", "ידיו", "אל", "העם", "ויברכם", "וירד", "מעשות", "החטאת", "והעולה", "והשלמים"]
def paragraph4 : List String := ["אימא", "קודם", "עבודה", "לא", "ס\"ד", "דכתיב", "וירד", "מעשות", "החטאת", "וגו'", "מי", "כתיב", "לעשות", "מעשות", "כתיב"]
def paragraph5 : List String := ["ולימרה", "אחר", "העבודה", "לא", "ס\"ד", "דכתיב", "זובח", "תודה"]
def paragraph6 : List String := ["מאי", "חזית", "דסמכת", "אהאי", "סמוך", "אהאי", "מסתברא", "עבודה", "והודאה", "חדא", "מילתא", "היא"]
def paragraph7 : List String := ["ומה", "ראו", "לומר", "שים", "שלום", "אחר", "ברכת", "כהנים", "דכתיב", "(במדבר", "ו,", "כז)", "ושמו", "את", "שמי", "על", "בני", "ישראל", "ואני", "אברכם", "ברכה", "דהקב\"ה", "שלום", "שנאמר", "(תהלים", "כט,", "יא)", "ה'", "יברך", "את", "עמו", "בשלום"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev order2362 : List String := ["service","thanksgiving","priestly blessing","peace"]

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 34).take 4 = ["וישא", "אהרן", "את", "ידיו"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 23).take 7 = ["ומה", "ראו", "לומר", "ברכת", "כהנים", "אחר", "הודאה"]) ∧
    (order2362[1]? = some "thanksgiving" ∧ order2362[2]? = some "priestly blessing") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 81).take 8 = ["ומה", "ראו", "לומר", "שים", "שלום", "אחר", "ברכת", "כהנים"]) ∧
    (order2362[3]? = some "peace" ∧ order2362.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrderOfTheFinalBlessings

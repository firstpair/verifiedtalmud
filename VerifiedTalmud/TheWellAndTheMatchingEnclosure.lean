import VerifiedTalmud.Catalog
/-! 20a:12–13. Fix a throw from the public domain. The initial observation uses permission to draw at a well. The reply adds the matching partition without a well. Hold the qualifying board layout fixed. The additional case separates the partition question from actual water drawing. -/
namespace Talmud.TheWellAndTheMatchingEnclosure
open Catalog

def paragraph12 : List String := ["אמר", "ר\"א", "הזורק", "לבין", "פסי", "הביראות", "חייב", "(א\"ל)", "פשיטא", "אי", "לאו", "מחיצה", "היא", "היכי", "משתרי", "ליה", "למלאות"]
def paragraph13 : List String := ["לא", "צריכא", "דעבד", "כעין", "פסי", "ביראות", "ברה\"ר", "וזרק", "לתוכה", "חייב"]

def words : List String := paragraph12 ++ paragraph13
abbrev obvious111 (well partition : Bool) := well && partition
abbrev extended111 (well partition : Bool) := obvious111 well partition || (!well && partition)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["אמר", "ר\"א", "הזורק", "לבין", "פסי", "הביראות", "חייב"] ∧
     (words.drop 9).take 8 = ["אי", "לאו", "מחיצה", "היא", "היכי", "משתרי", "ליה", "למלאות"] ∧
     (words.drop 19).take 5 = ["דעבד", "כעין", "פסי", "ביראות", "ברה\"ר"]) ∧
    (extended111 w p ≠ obvious111 w p ↔ w = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 7 = ["כעין", "פסי", "ביראות", "ברה\"ר", "וזרק", "לתוכה", "חייב"]) ∧
    (extended111 w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheWellAndTheMatchingEnclosure

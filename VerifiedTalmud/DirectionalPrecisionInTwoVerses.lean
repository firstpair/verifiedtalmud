import VerifiedTalmud.Catalog
/-! 27b:15–16. Transfer the strict sense of el to sprinkling. Isolate direction and hold other requirements fixed. Restrict the comparison to exact aim and a permitted deviation on the lenient interpretation. This is the proposed allocation of the teachings. -/
namespace Talmud.DirectionalPrecisionInTwoVerses
open Catalog

def paragraph15 : List String := ["ורבי", "יהודה", "דאמר", "אל", "פני", "הכפרת", "דוקא", "(במדבר", "יט,", "ד)", "והזה", "אל", "נכח", "נמי", "דוקא"]
def paragraph16 : List String := ["ורבנן", "מדהתם", "לאו", "דוקא", "ה\"נ", "לאו", "דוקא"]

def words : List String := paragraph15 ++ paragraph16
abbrev passesDirection (strict exact : Bool) := !strict || exact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["ורבי", "יהודה", "דאמר", "אל", "פני", "הכפרת", "דוקא"] ∧
     (words.drop 10).take 5 = ["והזה", "אל", "נכח", "נמי", "דוקא"]) ∧
    (passesDirection true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 7 = ["ורבנן", "מדהתם", "לאו", "דוקא", "ה\"נ", "לאו", "דוקא"]) ∧
    (passesDirection false e ≠ passesDirection true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DirectionalPrecisionInTwoVerses

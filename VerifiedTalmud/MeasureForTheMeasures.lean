import VerifiedTalmud.Catalog
/-! 63a:9–10. The baraita sets three days; the definition treats fewer as not yet fermented. He lists four pairs, child or elder, man or woman, covered or exposed, summer or winter, which is eight possibilities to settle. -/
namespace Talmud.MeasureForTheMeasures
open Catalog

def paragraph9 : List String := ["מי", "רגלים", "שהחמיצו", "תנא", "כמה", "חימוצן", "שלשה", "ימים"]
def paragraph10 : List String := ["א\"ר", "יוחנן", "כל", "שיעורי", "חכמים", "בכתמים", "צריך", "שיעור", "לשיעורן", "דילד", "או", "דזקן", "דאיש", "או", "דאשה", "מכוסים", "או", "מגולים", "בימות", "החמה", "או", "בימות", "הגשמים"]

def words : List String := paragraph9 ++ paragraph10
abbrev fermented (days : Nat) := decide (3 ≤ days)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["יוחנן", "כל", "שיעורי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["כמה", "חימוצן", "שלשה", "ימים"]) ∧
    (fermented 3 = true ∧ fermented 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (pairs : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 14 = ["דילד", "או", "דזקן", "דאיש", "או", "דאשה", "מכוסים", "או", "מגולים", "בימות", "החמה", "או", "בימות", "הגשמים"]) ∧
    (pairs = 4 → 2 * pairs = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeasureForTheMeasures

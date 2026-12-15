import VerifiedTalmud.Catalog
/-! 7a:1–2. Apply Rabbi Yohanan’s necessary condition for sanctification by a service vessel. The implication alone admits both results when the requisite intent is present. -/
namespace Talmud.ReturningTheHandfulWithoutIntent
open Catalog

def paragraph1 : List String := ["וכי", "מהדר", "ליה", "לקומץ", "לדוכתיה", "תקדוש", "ולפסול"]
def paragraph2 : List String := ["אמר", "ר'", "יוחנן", "זאת", "אומרת", "כלי", "שרת", "אין", "מקדשין", "אלא", "מדעת"]

def words : List String := paragraph1 ++ paragraph2
abbrev consistent (intent sanctified : Bool) := sanctified = true → intent = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["אמר", "ר'", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["וכי", "מהדר", "ליה", "לקומץ", "לדוכתיה", "תקדוש", "ולפסול"] ∧
     (words.drop 14).take 4 = ["אין", "מקדשין", "אלא", "מדעת"]) ∧
    (consistent false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 6 = ["כלי", "שרת", "אין", "מקדשין", "אלא", "מדעת"]) ∧
    (consistent true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReturningTheHandfulWithoutIntent

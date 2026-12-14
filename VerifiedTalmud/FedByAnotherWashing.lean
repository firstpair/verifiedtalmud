import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107b:4–5. The flag records washing beforehand. The model states the stricter side of the question. On this reading the one fed had already washed, so the incident proves nothing about one who had not. -/
namespace Talmud.FedByAnotherWashing
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "אוכל", "מחמת", "מאכיל", "צריך", "נטילת", "ידים", "או", "לא", "ת\"ש", "דרב", "הונא", "בר", "סחורה", "הוה", "קאי", "קמיה", "דרב", "המנונא", "בלם", "ליה", "אומצא", "ואכיל", "אמר", "ליה", "אי", "לאו", "דרב", "המנונא", "את", "לא", "ספינא", "לך"]
def paragraph5 : List String := ["מאי", "טעמא", "לאו", "משום", "דזהיר", "ולא", "נגע", "לא", "דזריז", "קדים", "ומשי", "ידיה", "מעיקרא"]

def words : List String := paragraph4 ++ paragraph5
abbrev needsWash (washedBefore : Bool) := !washedBefore

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-sehora» then decide ((words.drop 12).take 3 = ["הונא", "בר", "סחורה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna-b-sehora» = true ∧
     (words.drop 2).take 8 = ["אוכל", "מחמת", "מאכיל", "צריך", "נטילת", "ידים", "או", "לא"]) ∧
    (needsWash w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-huna-b-sehora» = true ∧
     (words.drop 42).take 5 = ["דזריז", "קדים", "ומשי", "ידיה", "מעיקרא"]) ∧
    (needsWash true = false ∧ (needsWash w = false → w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FedByAnotherWashing

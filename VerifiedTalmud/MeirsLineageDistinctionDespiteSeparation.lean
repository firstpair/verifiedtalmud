import VerifiedTalmud.Catalog
/-! 86a:15–16. OtherDate denotes the foreign dating case. Hold fixed the view requiring separation here and use the aligned explanation of the Sages. In the proposed resolution only the other case receives the adverse lineage classification. -/
namespace Talmud.MeirsLineageDistinctionDespiteSeparation
open Catalog

def paragraph15 : List String := ["הניחא", "למ\"ד", "הכא", "לא", "תצא", "אלא", "למ\"ד", "תצא", "מאי", "איכא", "למימר", "(התם", "הולד", "ממזר", "הכא", "הולד", "כשר"]
def paragraph16 : List String := ["הניחא", "לר'", "מאיר", "אלא", "לרבנן", "מאי", "איכא", "למימר)", "מוקים", "לה", "כדרבי", "מאיר", "והתם", "הולד", "ממזר", "הכא", "הולד", "כשר"]

def words : List String := paragraph15 ++ paragraph16
abbrev teacher := «rabbi-meir»
abbrev flawed (meir otherDate : Bool) := meir && otherDate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 11 = ["למ\"ד", "תצא", "מאי", "איכא", "למימר", "(התם", "הולד", "ממזר", "הכא", "הולד", "כשר"]) ∧
    (flawed m true ≠ flawed m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 4 = ["מוקים", "לה", "כדרבי", "מאיר"] ∧
     (words.drop 29).take 6 = ["והתם", "הולד", "ממזר", "הכא", "הולד", "כשר"]) ∧
    (teacher = «rabbi-meir» ∧ flawed true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MeirsLineageDistinctionDespiteSeparation

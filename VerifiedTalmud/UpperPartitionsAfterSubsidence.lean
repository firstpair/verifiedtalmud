import VerifiedTalmud.Catalog
/-! 25a:15–16. Fix the upper partitions as standing. Distinguish dwelling within their space from reliance on them below. Compare both answers to Rabba bar bar Hana’s question without deciding between them. -/
namespace Talmud.UpperPartitionsAfterSubsidence
open Catalog

def paragraph15 : List String := ["מאי", "טעמא", "הואיל", "ובאויר", "מחיצות", "העליונות", "הוא", "דר"]
def paragraph16 : List String := ["בעי", "רבה", "בר", "בר", "חנה", "נבלעו", "מחיצות", "התחתונות", "והעליונות", "קיימות", "מהו"]

def words : List String := paragraph15 ++ paragraph16
abbrev effectiveUpper (dwellsAbove lowerGone newlyCounts : Bool) := dwellsAbove || (lowerGone && newlyCounts)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (d n : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 2).take 6 = ["הואיל", "ובאויר", "מחיצות", "העליונות", "הוא", "דר"]) ∧
    (effectiveUpper d false n = d ∧ effectiveUpper true true n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

theorem consequence (d g : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 8).take 11 = ["בעי", "רבה", "בר", "בר", "חנה", "נבלעו", "מחיצות", "התחתונות", "והעליונות", "קיימות", "מהו"]) ∧
    (effectiveUpper d g true ≠ effectiveUpper d g false ↔ d = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

end Talmud.UpperPartitionsAfterSubsidence

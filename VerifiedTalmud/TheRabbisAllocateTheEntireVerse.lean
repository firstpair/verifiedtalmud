import VerifiedTalmud.Catalog
/-! 71a:14–15. The reply begins with the word for the whole. The aligned explanation identifies Rabbi as Yehuda HaNasi. Assume the earlier teaching as described in the aligned explanation and hold the other offering requirements fixed. -/
namespace Talmud.TheRabbisAllocateTheEntireVerse
open Catalog

def paragraph14 : List String := ["ולרבנן", "האי", "קרא", "למה", "לי"]
def paragraph15 : List String := ["כוליה", "לכדרבי", "הוא", "דאתא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev teacher := «rabi»
abbrev withinScope (unaware food entry : Bool) := unaware && (food || entry)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 1 = ["לכדרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ולרבנן", "האי", "קרא", "למה", "לי"] ∧
     (words.drop 5).take 4 = ["כוליה", "לכדרבי", "הוא", "דאתא:"]) ∧
    (teacher = «rabi» ∧ paragraph15.head? = some "כוליה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["כוליה", "לכדרבי", "הוא", "דאתא:"]) ∧
    (withinScope u f true ≠ withinScope u f false ↔ u = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases f <;> decide

end Talmud.TheRabbisAllocateTheEntireVerse

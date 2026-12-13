import VerifiedTalmud.Catalog
/-! 78b:17. Partition status is common ground. Model obstruction by whether the material was left in place permanently. The classifications differ only when the latter condition fails. For both permanence choices, the obstruction verdict recovers that choice. No function of partition status can do the same. -/
namespace Talmud.AbayeAndTheTwoMeaningsOfPartition
open Catalog

def words : List String := ["אמר", "אביי", "לענין", "מחיצה", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מחיצה", "אבל", "לענין", "חציצה", "אי", "בטלי'", "חייץ", "ואי", "לא", "בטלי'", "לא", "חייץ:"]

def tests (permanent : Bool) := (true, permanent)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["לענין", "מחיצה", "כולי", "עלמא", "לא", "פליגי", "דהויא", "מחיצה"] ∧
     (words.drop 10).take 3 = ["אבל", "לענין", "חציצה"] ∧
     (words.drop 19).take 2 = ["לא", "חייץ:"]) ∧
    ((tests p).1 ≠ (tests p).2 ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 2 = ["דהויא", "מחיצה"] ∧
     (words.drop 10).take 3 = ["אבל", "לענין", "חציצה"]) ∧
    ((∀ p, (tests p).2 = p) ∧ ¬ ∃ f : Bool → Bool, ∀ p, f (tests p).1 = p) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide,?_⟩; rintro ⟨f,h⟩; have e := (h false).symm.trans (h true); contradiction

end Talmud.AbayeAndTheTwoMeaningsOfPartition

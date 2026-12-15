import VerifiedTalmud.Catalog
/-! 45b:15–16. Count the repeated question word for the upper floor, portico and nested houses. Demonstrate that different hypothetical outcomes for the upper floor and portico can coexist with a record that gives no verdict. -/
namespace Talmud.ThreeUnresolvedPairsOfLocations
open Catalog

def paragraph15 : List String := ["אמר", "עולא", "בעו", "במערבא", "בית", "ועלייה", "מהו", "בית", "ואכסדרא", "מהו", "שני", "בתים", "זה", "לפנים", "מזה", "מהו"]
def paragraph16 : List String := ["תיקו"]

def words : List String := paragraph15 ++ paragraph16
inductive Pairing where | upper | portico | nested deriving DecidableEq
abbrev reported (proposed : Bool) : Option Bool := if paragraph16 = ["תיקו"] then none else some proposed
abbrev compatible (answer : Pairing → Bool) (p : Pairing) := reported (answer p) = none

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 4).take 3 = ["בית", "ועלייה", "מהו"] ∧
     (words.drop 7).take 3 = ["בית", "ואכסדרא", "מהו"] ∧
     (words.drop 10).take 6 = ["שני", "בתים", "זה", "לפנים", "מזה", "מהו"]) ∧
    (paragraph15.count "מהו" = 3 ∧ paragraph16 = ["תיקו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 6 = ["שני", "בתים", "זה", "לפנים", "מזה", "מהו"] ∧
     (words.drop 16).take 1 = ["תיקו"]) ∧
    (∃ a : Pairing → Bool, a .upper ≠ a .portico ∧ ∀ p, compatible a p) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun p => decide (p = .upper), by decide, ?_⟩
  intro p; cases p <;> decide

end Talmud.ThreeUnresolvedPairsOfLocations

import VerifiedTalmud.Catalog
/-! 24b:1. Use one property covered by Rabbi Yoshiya’s comparison. Leave the particular property unspecified here. Give a logical counterexample to replacing the two directions with one. -/
namespace Talmud.ReciprocalComparisonUnderHerHusband
open Catalog

def words : List String := ["שעמום", "ורבי", "יאשיה", "האי", "תחת", "אישה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "להקיש", "איש", "לאשה", "ואשה", "לאיש"]

abbrev reciprocal (man woman : Bool) : Prop := (man = true → woman = true) ∧ (woman = true → man = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 1).take 2 = ["ורבי", "יאשיה"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 1).take 8 = ["ורבי", "יאשיה", "האי", "תחת", "אישה", "מאי", "עביד", "ליה"] ∧
     (words.drop 11).take 5 = ["להקיש", "איש", "לאשה", "ואשה", "לאיש"]) ∧
    (reciprocal m w ↔ m = w) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 11).take 5 = ["להקיש", "איש", "לאשה", "ואשה", "לאיש"]) ∧
    ((false = true → true = true) ∧ ¬ reciprocal false true) := by
  refine ⟨by decide, ?_⟩
  simp [reciprocal]

end Talmud.ReciprocalComparisonUnderHerHusband

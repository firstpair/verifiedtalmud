import VerifiedTalmud.Catalog
/-! 67a:1. The account of Nakdimon continues from 66b:14. Use illustrative amounts to separate a motive of honor from falling short of the amount expected. Hold the motive of honor absent. Model greater means by a higher expected contribution without positing a fixed rate. -/
namespace Talmud.AccordingToTheCamelIsTheBurden
open Catalog

def words : List String := ["מציעין", "תחתיו", "ובאין", "עניים", "ומקפלין", "אותן", "מאחריו", "איבעית", "אימא", "לכבודו", "הוא", "דעבד", "ואיבעית", "אימא", "כדבעי", "ליה", "למיעבד", "לא", "עבד", "כדאמרי", "אינשי", "לפום", "גמלא", "שיחנא"]

abbrev objection1666 (honor : Bool) (gift target : Nat) := honor ∨ gift < target
def inPassage (p : Person) : Bool := [«nakdimon»].contains p

theorem textualCase  :
    (inPassage «nakdimon» = true ∧
     (words.drop 7).take 5 = ["איבעית", "אימא", "לכבודו", "הוא", "דעבד"] ∧
     (words.drop 14).take 5 = ["כדבעי", "ליה", "למיעבד", "לא", "עבד"]) ∧
    ((1 : Nat) ≥ 1 ∧ (1 : Nat) < 2 ∧ objection1666 true 1 1 ∧ objection1666 false 1 2) := by
  refine ⟨by decide, ?_⟩
  simp [objection1666]

theorem consequence (g a b : Nat) :
    (inPassage «nakdimon» = true ∧
     (words.drop 21).take 3 = ["לפום", "גמלא", "שיחנא"]) ∧
    ((¬ objection1666 false g a ∧ objection1666 false g b) ↔ a ≤ g ∧ g < b) := by
  refine ⟨by decide, ?_⟩
  simp [objection1666]

end Talmud.AccordingToTheCamelIsTheBurden

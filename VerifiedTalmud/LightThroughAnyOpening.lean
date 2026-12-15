import VerifiedTalmud.Catalog
/-! 59a:11. Hold absence of protest fixed. Positive size represents an actual opening and the ordinary threshold is a parameter. Compare the same positive opening under ordinary and lighting purposes, ignoring other exceptions. -/
namespace Talmud.LightThroughAnyOpening
open Catalog

def words : List String := ["אמר", "שמואל", "ולאורה", "אפי'", "כל", "שהוא", "יש", "לו", "חזקה:"]

abbrev qualifies (light : Bool) (size threshold : Nat) := 0 < size ∧ (light = true ∨ threshold ≤ size)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 7 = ["ולאורה", "אפי'", "כל", "שהוא", "יש", "לו", "חזקה:"]) ∧
    (qualifies true (n+1) t) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies]

theorem consequence (n t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["כל", "שהוא", "יש", "לו", "חזקה:"]) ∧
    ((qualifies true (n+1) t ∧ ¬ qualifies false (n+1) t) ↔ n+1 < t) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies]

end Talmud.LightThroughAnyOpening

import VerifiedTalmud.Catalog
/-! 79a:12. Following the aligned reading, count days since the last inspection before discovery of vinegar. The later status is uncertain. Assume one designation on each elapsed day. The barrel is offered as a challenge to Shmuel. -/
namespace Talmud.ShmuelAndTheInspectedWine
open Catalog

def words : List String := ["ושמואל", "מאי", "שנא", "מחבית", "דתניא", "היה", "בודק", "את", "החבית", "להפריש", "עליה", "תרומה", "והולך", "ואחר", "כך", "נמצאת", "חומץ", "כל", "ג'", "ימים", "ודאי", "מיכן", "ואילך", "ספק"]

abbrev certain (elapsed : Nat) := elapsed ≤ 3
abbrev uncertainDays (elapsed : Nat) := elapsed - 3

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 7 = ["כל", "ג'", "ימים", "ודאי", "מיכן", "ואילך", "ספק"]) ∧
    ((certain d ∧ ¬ certain (d+1)) ↔ d = 3) := by
  refine ⟨by decide, ?_⟩
  unfold certain
  omega

theorem consequence (d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ושמואל", "מאי", "שנא", "מחבית"] ∧
     (words.drop 9).take 4 = ["להפריש", "עליה", "תרומה", "והולך"] ∧
     (words.drop 21).take 3 = ["מיכן", "ואילך", "ספק"]) ∧
    (min d 3 + uncertainDays d = d ∧ (uncertainDays d = 0 ↔ certain d)) := by
  refine ⟨by decide, ?_⟩
  unfold uncertainDays certain
  omega

end Talmud.ShmuelAndTheInspectedWine

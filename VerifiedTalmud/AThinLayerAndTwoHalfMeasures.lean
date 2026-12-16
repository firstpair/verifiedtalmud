import VerifiedTalmud.Catalog
/-! 124b:1–2. The answer repeats the same thin-layer qualification around here too. The second occurrence closes the discussion from 124a. Use the mishnah resumed by the heading, under Rabbi Yishmael’s view. Count distinct pieces in half-olive units. Exactly two single halves distinguish these tests. -/
namespace Talmud.AThinLayerAndTwoHalfMeasures
open Catalog

def paragraph1 : List String := ["במרודד", "הכא", "נמי", "במרודד:"]
def paragraph2 : List String := ["היו", "עליו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev carried154 (first second : Nat) := 2 ≤ first + second
abbrev touched154 (first second : Nat) := 2 ≤ first ∨ 2 ≤ second

theorem textualCase  :
    ((words.drop 0).take 4 = ["במרודד", "הכא", "נמי", "במרודד:"]) ∧
    (paragraph1 = ["במרודד","הכא","נמי","במרודד:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 4).take 2 = ["היו", "עליו:"]) ∧
    ((carried154 a b ∧ ¬ touched154 a b) ↔ a = 1 ∧ b = 1) := by
  refine ⟨by decide, ?_⟩
  unfold carried154 touched154; omega

end Talmud.AThinLayerAndTwoHalfMeasures

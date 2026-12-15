import VerifiedTalmud.Catalog
/-! 18a:13–14. Full damage for the loaf and half damage for the stack: a loaf worth 40 and a stack worth 100 come to 90. The stack is treated like damage from pebbles, which pays half; a stack of 60 alone costs 30. -/
namespace Talmud.DogTookAGlowingLoaf
open Catalog

def paragraph13 : List String := ["ת\"ש", "הכלב", "שנטל", "חררה", "והלך", "לגדיש", "ואכל", "החררה", "והדליק", "את", "הגדיש", "על", "החררה", "משלם", "נזק", "שלם", "ועל", "הגדיש", "משלם", "חצי", "נזק"]
def paragraph14 : List String := ["מאי", "טעמא", "לאו", "משום", "דהויא", "להו", "צרורות", "ותני", "עלה", "משלם", "חצי", "נזק", "מגופו"]

def words : List String := paragraph13 ++ paragraph14
abbrev pays (loafLoss stackLoss : Nat) : Nat := loafLoss + stackLoss / 2

theorem textualCase  :
    ((words.drop 11).take 10 = ["על", "החררה", "משלם", "נזק", "שלם", "ועל", "הגדיש", "משלם", "חצי", "נזק"]) ∧
    (pays 40 100 = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Nat) :
    ((words.drop 28).take 6 = ["ותני", "עלה", "משלם", "חצי", "נזק", "מגופו"]) ∧
    (s = 60 → pays 0 s = 30) := by
  refine ⟨by decide, ?_⟩
  unfold pays
  omega

end Talmud.DogTookAGlowingLoaf

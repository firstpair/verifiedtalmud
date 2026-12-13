import VerifiedTalmud.Catalog
/-! 34a:11. Model a transition by starting below the boundary and ending at or beyond it. To cross both twelve and thirteen one must start below twelve and finish at least at thirteen. For integer endpoints, the only possible starting value is twelve. The model compares the two numbers independently of the personal circumstances in the passage. -/
namespace Talmud.AmramAndRavOnCrossingTheTwoBoundaries
open Catalog

def words : List String := ["אמר", "רב", "עמרם", "אמר", "רב", "בשופעות", "מתוך", "י\"ג", "לאחר", "שלשה", "עשר", "לאחיובי", "אינהו", "מתוך", "שנים", "עשר", "לאחר", "שנים", "עשר", "לחיובי", "אינהי:"]

def spans (early late boundary : Nat) := early < boundary ∧ boundary ≤ late

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 2 = ["רב", "עמרם"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "בשופעות"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["מתוך", "י\"ג", "לאחר", "שלשה", "עשר"] ∧
     (words.drop 13).take 6 = ["מתוך", "שנים", "עשר", "לאחר", "שנים", "עשר"]) ∧
    (spans a b 12 ∧ spans a b 13 ↔ a < 12 ∧ 13 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold spans
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["לאחר", "שלשה", "עשר"] ∧
     (words.drop 16).take 3 = ["לאחר", "שנים", "עשר"]) ∧
    (spans a b 13 ∧ ¬ spans a b 12 ↔ a = 12 ∧ 13 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold spans
  omega

end Talmud.AmramAndRavOnCrossingTheTwoBoundaries

import VerifiedTalmud.Catalog
/-! 7a:11. In Rava’s pair of formulations the only accepted wording puts the qualification on the person making the offer. The two formulations cannot be exchanged without changing the outcome. Abaye presses for a symmetric reading. No rule giving a single answer to both wordings can reproduce both of Rava’s decisions. -/
namespace Talmud.HalfOfTheOfferInKiddushin
open Catalog

def words : List String := ["אמר", "רבא", "התקדשי", "לי", "לחציי", "מקודשת", "חצייך", "מקודשת", "לי", "אינה", "מקודשת", "אמר", "ליה", "אביי", "לרבא", "מאי", "שנא", "חצייך", "מקודשת", "לי", "דאינה", "מקודשת", "אשה", "אמר", "רחמנא", "ולא", "חצי", "אשה", "ה\"נ", "איש", "אמר", "רחמנא", "ולא", "חצי", "איש"]

inductive Wording where | halfOfOfferer | halfOfRecipient deriving DecidableEq
def ravaDecision (w : Wording) := decide (w = .halfOfOfferer)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (x y : Wording) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 9 = ["התקדשי", "לי", "לחציי", "מקודשת", "חצייך", "מקודשת", "לי", "אינה", "מקודשת"]) ∧
    (ravaDecision x ≠ ravaDecision y ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["אמר", "ליה", "אביי", "לרבא", "מאי", "שנא"] ∧
     (words.drop 22).take 6 = ["אשה", "אמר", "רחמנא", "ולא", "חצי", "אשה"] ∧
     (words.drop 29).take 6 = ["איש", "אמר", "רחמנא", "ולא", "חצי", "איש"]) ∧
    (¬ ∃ rule : Wording → Bool, rule .halfOfOfferer = rule .halfOfRecipient ∧ ∀ w, rule w = ravaDecision w) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rule,same,h⟩
  rw [h,h] at same
  contradiction

end Talmud.HalfOfTheOfferInKiddushin

import VerifiedTalmud.Catalog
/-! 13a:11. Assume the debtor acknowledges the note. Test a joint risk of prior repayment and collusion against purchasers. Require all live possibilities to avoid this particular risk. Compare the same innocent explanation with and without a collusive alternative. -/
namespace Talmud.FoundNoteAndCollusionRisk
open Catalog

def words : List String := ["אמר", "לך", "אביי", "מתני'", "היינו", "טעמא", "דחייש", "לפרעון", "ולקנוניא"]

abbrev risk (repaid collusion : Bool) := repaid && collusion
abbrev returnSafe (possibilities : List (Bool × Bool)) := possibilities.all fun p => !(risk p.1 p.2)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 9 = ["אמר", "לך", "אביי", "מתני'", "היינו", "טעמא", "דחייש", "לפרעון", "ולקנוניא"]) ∧
    (risk r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["דחייש", "לפרעון", "ולקנוניא"]) ∧
    (returnSafe [(false,false)] = true ∧ returnSafe [(false,false),(true,true)] = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FoundNoteAndCollusionRisk

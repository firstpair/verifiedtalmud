import VerifiedTalmud.Catalog
/-! 149b:1. Beit Hillel’s concern follows the unpriced loan on 149a. Compare the values of a fixed quantity at loan and return. For a rise of d in the value of that quantity the excess is precisely d. The rule addresses the risk before prices are known. -/
namespace Talmud.AnUnpricedLoanAndAppreciation
open Catalog

def words : List String := ["וכדברי", "(ב\"ה)", "אף", "משום", "רבית"]

abbrev extra362 (initial returned : Nat) := returned - initial

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 5 = ["וכדברי", "(ב\"ה)", "אף", "משום", "רבית"]) ∧
    (0 < extra362 a b ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  unfold extra362
  omega

theorem consequence (a d : Nat) :
    ((words.drop 2).take 3 = ["אף", "משום", "רבית"]) ∧
    (extra362 a (a+d) = d) := by
  refine ⟨by decide, ?_⟩
  unfold extra362
  omega

end Talmud.AnUnpricedLoanAndAppreciation

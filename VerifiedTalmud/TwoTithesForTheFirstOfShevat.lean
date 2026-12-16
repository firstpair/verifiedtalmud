import VerifiedTalmud.Catalog
/-! 14b:1. Rabbi Akiva’s picking on the first is described on 14a. At the transition from year two to three or five to six the new classification calls for poor tithe and the earlier one for second tithe. Beit Shammai starts the year on the first and Beit Hillel on the fifteenth. The interval includes its first day only at the lower boundary. -/
namespace Talmud.TwoTithesForTheFirstOfShevat
open Catalog

def words : List String := ["אחד", "כדברי", "ב\"ש", "ואחד", "כדברי", "ב\"ה"]

abbrev poor800 (day boundary : Nat) := boundary ≤ day

theorem textualCase  :
    ((words.drop 0).take 6 = ["אחד", "כדברי", "ב\"ש", "ואחד", "כדברי", "ב\"ה"]) ∧
    (poor800 1 1 ∧ ¬ poor800 1 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 0).take 6 = ["אחד", "כדברי", "ב\"ש", "ואחד", "כדברי", "ב\"ה"]) ∧
    ((poor800 d 1 ∧ ¬ poor800 d 15) ↔ 1 ≤ d ∧ d < 15) := by
  refine ⟨by decide, ?_⟩
  unfold poor800
  omega

end Talmud.TwoTithesForTheFirstOfShevat

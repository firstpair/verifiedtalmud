import VerifiedTalmud.Catalog
/-! 15b:1. Count going out and leaving a remainder separately against the two negative commands. Keep the second reported action fixed. Refraining from the first still leaves one violation. -/
namespace Talmud.TwoCommandsAndTwoContraryActs
open Catalog

def words : List String := ["{שמות", "טז", "}", "אל", "תצאו", "ויצאו", "אל", "תותירו", "ויותירו"]

abbrev violations105 (went kept : Bool) := went.toNat + kept.toNat

theorem textualCase (w k : Bool) :
    ((words.drop 3).take 3 = ["אל", "תצאו", "ויצאו"] ∧
     (words.drop 6).take 3 = ["אל", "תותירו", "ויותירו"]) ∧
    (violations105 w k = 2 ↔ w = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

theorem consequence (w : Bool) :
    ((words.drop 3).take 6 = ["אל", "תצאו", "ויצאו", "אל", "תותירו", "ויותירו"]) ∧
    (violations105 w true ≠ 0 ∧ violations105 false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoCommandsAndTwoContraryActs

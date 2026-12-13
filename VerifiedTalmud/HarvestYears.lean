import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 106a:9-11. Rav Naḥman bar Yitzḥak invokes produce anywhere. Rav Ashi’s objection prompts the separate Sabbatical exclusion.
MODEL: Classify years with produce into local and elsewhere-only. Count Sabbatical years in the latter group when produce exists abroad.
-/
namespace Talmud.HarvestYears
open Catalog

def test (v : Person) (localCrop foreignOnly sabbath credit : Nat) := v=«rav-nahman-b-yitzhak» ∧ sabbath≤foreignOnly ∧ credit+sabbath=localCrop+foreignOnly

theorem strict (l f s n : Nat) (h : test «rav-nahman-b-yitzhak» l f s n) :
    (l<n ∧ n<l+f) ↔ 0<s ∧ s<f := by
  simp [test] at * <;> omega

theorem exchange (l f s n k : Nat) (h : test «rav-nahman-b-yitzhak» l f s n) :
    test «rav-nahman-b-yitzhak» l (f+k) (s+k) n ∧ test «rav-nahman-b-yitzhak» l (f+k) s (n+k) := by
  simp [test] at * <;> omega

end Talmud.HarvestYears

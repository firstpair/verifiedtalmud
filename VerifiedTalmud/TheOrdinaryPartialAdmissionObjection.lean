import VerifiedTalmud.Catalog
/-! 42b:1. Fix an external claimant and an admission by the defendant. Work in integral units and omit further monetary thresholds. For any positive admission, distinct ordinary claims can have the same two features. This illustrates why the formula alone cannot distinguish the exceptional case. -/
namespace Talmud.TheOrdinaryPartialAdmissionObjection
open Catalog

def words : List String := ["כולהו", "נמי", "טענת", "אחרים", "והודאת", "עצמו", "נינהו"]

abbrev signature274 (claim admission : Nat) := 0 < admission ∧ admission < claim

theorem textualCase (c a : Nat) :
    ((words.drop 2).take 4 = ["טענת", "אחרים", "והודאת", "עצמו"]) ∧
    (signature274 c a ↔ 1 ≤ a ∧ a + 1 ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold signature274
  omega

theorem consequence (a : Nat) :
    ((words.drop 0).take 7 = ["כולהו", "נמי", "טענת", "אחרים", "והודאת", "עצמו", "נינהו"]) ∧
    (a > 0 → signature274 (a+1) a ∧ signature274 (a+2) a ∧ a+1 ≠ a+2) := by
  refine ⟨by decide, ?_⟩
  unfold signature274
  omega

end Talmud.TheOrdinaryPartialAdmissionObjection

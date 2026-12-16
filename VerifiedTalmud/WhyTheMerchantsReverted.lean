import VerifiedTalmud.Catalog
/-! 51a:1. Under the proposed reading of Rav Naḥman on 50b the seller can already retract at any time. The proposed explanation concerns buyers who can still retract under Rabbi Tarfon but are too late under the Rabbis. -/
namespace Talmud.WhyTheMerchantsReverted
open Catalog

def words : List String := ["משום", "הכי", "חזרו"]

abbrev recourse185 (seller : Bool) (elapsed deadline : Nat) := seller = true ∨ elapsed ≤ deadline

theorem textualCase (e a b : Nat) :
    ((words.drop 0).take 3 = ["משום", "הכי", "חזרו"]) ∧
    (recourse185 true e a ↔ recourse185 true e b) := by
  refine ⟨by decide, ?_⟩
  simp [recourse185]

theorem consequence (e a b : Nat) :
    ((words.drop 0).take 3 = ["משום", "הכי", "חזרו"]) ∧
    ((recourse185 false e b ∧ ¬ recourse185 false e a) ↔ a < e ∧ e ≤ b) := by
  refine ⟨by decide, ?_⟩
  simp [recourse185] <;> omega

end Talmud.WhyTheMerchantsReverted

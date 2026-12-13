import VerifiedTalmud.Catalog

namespace Talmud.SabbathOvershoot
open Catalog

/- SOURCE: Bava Kamma 26b:7–8.
MODELING: Restrict to the Sabbath intent analysis of the two stated distance pairs in cubits. The longer intention allows liability only on acceptance of any endpoint. -/

def examples (planned : Nat) (actual : Nat) := (planned=2 ∧ actual=4) ∨ (planned=4 ∧ actual=8)

def sabbath (planned : Nat) (unrestricted : Prop) := planned≥4 ∧ unrestricted

theorem actualDistanceInsufficient (planned : Nat) (actual : Nat) (unrestricted : Prop) : examples planned actual → actual≥4 ∧ (sabbath planned unrestricted ↔ actual=8 ∧ unrestricted) := by
  unfold examples sabbath at *
  grind

theorem missingElement (planned : Nat) (actual : Nat) (unrestricted : Prop) : examples planned actual → planned>2 → ¬sabbath planned unrestricted → ¬unrestricted ∧ actual=8 := by
  unfold examples sabbath at *
  grind

end Talmud.SabbathOvershoot

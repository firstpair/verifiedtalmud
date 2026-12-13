import VerifiedTalmud.Catalog

namespace Talmud.UnfinishedRoute
open Catalog

/- SOURCE: Niddah 24b:18.
MODELING: Test the report attributed alternatively to Abba Shaul and Yohanan. Use parasangs and a retraced route of equal length. Model the reported identification with Og, not historical anatomy. -/

def account (p : Person) (traveled : Nat) (extent : Nat) := p=«og» ∧ traveled=3 ∧ traveled<extent

def trip (traveled : Nat) (back : Nat) := back=traveled

theorem residualLength (traveled : Nat) (extent : Nat) : account «og» traveled extent → 1≤extent-traveled := by
  unfold account at *
  grind

theorem roundTripBound (traveled : Nat) (extent : Nat) (back : Nat) : account «og» traveled extent → trip traveled back → traveled+back=6 ∧ traveled+back<2*extent := by
  unfold account trip at *
  grind

end Talmud.UnfinishedRoute

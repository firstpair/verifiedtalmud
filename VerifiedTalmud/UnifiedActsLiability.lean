import VerifiedTalmud.Catalog

namespace Talmud.UnifiedActsLiability
open Catalog

/- SOURCE: Sanhedrin 34b:7.
MODELING: Read Abaye's grouping under Akiva for one incident. Count one charge for any nonempty group and zero for an empty group. -/

def grouped (p : Person) (acts : Nat) (charges : Nat) := p=abaye ∧ ((acts=0 ∧ charges=0) ∨ (0<acts ∧ charges=1))

theorem separateAccountingFails (acts : Nat) (charges : Nat) : grouped abaye acts charges → (charges<acts ↔ 2≤acts) := by
  unfold grouped at *
  grind

theorem noIncreaseOnceBegun (acts : Nat) (charges : Nat) : grouped abaye acts charges → 0<acts → ∀ k : Nat, grouped abaye (acts+k) charges := by
  unfold grouped at *
  grind

end Talmud.UnifiedActsLiability

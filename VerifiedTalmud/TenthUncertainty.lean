import VerifiedTalmud.Catalog

namespace Talmud.TenthUncertainty
open Catalog

/- SOURCE: Bekhorot 53b:2–4.
MODELING: Count all possible tenth candidates. With no control of the ordering any candidate can emerge tenth. Reserve counts unaffected candidates. -/

def partitioned (total : Nat) (covered : Nat) (reserve : Nat) := covered+reserve=total

def universal (total : Nat) (covered : Nat) := total≤covered

theorem exhaustion (total : Nat) (covered : Nat) (reserve : Nat) : partitioned total covered reserve → (universal total covered ↔ reserve=0) := by
  unfold partitioned universal at *
  grind

theorem firstbornDistinction (total : Nat) (covered : Nat) (reserve : Nat) : partitioned total covered reserve → universal total covered → ∀ n : Nat, (0<reserve+n ↔ 0<n) := by
  unfold partitioned universal at *
  grind

end Talmud.TenthUncertainty

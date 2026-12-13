import VerifiedTalmud.Catalog

namespace Talmud.EntranceSharesDifference
open Catalog

/- SOURCE: Bava Batra 11a:13.
MODELING: Use Hisda's supported rule for one and two gates, assuming the remainder divides into two equal integral shares of size rest. Total denotes allocable units on this scale. -/

def allocation (p : Person) (rest : Nat) (one : Nat) (two : Nat) (total : Nat) := p=«rav-chisda» ∧ one=4+rest ∧ two=8+rest ∧ total=one+two

theorem stableDifference (rest : Nat) (one : Nat) (two : Nat) (total : Nat) : allocation «rav-chisda» rest one two total → two=one+4 ∧ total=12+2*rest := by
  unfold allocation at *
  grind

theorem doublingBoundary (rest : Nat) (one : Nat) (two : Nat) (total : Nat) : allocation «rav-chisda» rest one two total → (two=2*one ↔ rest=0) ∧ (two<2*one ↔ 12<total) := by
  unfold allocation at *
  grind

end Talmud.EntranceSharesDifference

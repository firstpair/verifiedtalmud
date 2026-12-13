import VerifiedTalmud.Catalog
/-! 42b:11. Hold the dedication of all assets fixed. The presumption of credibility applies in the deathbed case. -/
namespace Talmud.TreasuryReliance
open Catalog

def credit (p : Person) (dying : Bool) (claim : Nat) : Option Nat :=
  if p = «rav-huna» ∧ dying then some claim else none
theorem distinction (n : Nat) :
    credit «rav-huna» true n ≠ credit «rav-huna» false n ∧ credit «rav-huna» false n ≠ some 0 := by simp [credit]
theorem hundred (d : Bool) (n : Nat) : credit «rav-huna» d n = some 100 ↔ d = true ∧ n = 100 := by
  cases d <;> simp [credit]

end Talmud.TreasuryReliance

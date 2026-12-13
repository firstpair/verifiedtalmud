import VerifiedTalmud.Catalog
/-! 15a:3. Abbahu’s proposed reading, not the resolution of the later objection. -/
namespace Talmud.ValuationPanelSizes
open Catalog

def seats (p : Person) (land : Bool) := if p = «rabbi-abahu» then (if land then 10 else 3) else 0
theorem gap (n : Nat) : (seats «rabbi-abahu» false ≤ n ∧ n < seats «rabbi-abahu» true) ↔ 3 ≤ n ∧ n ≤ 9 := by
  simp [seats]; omega
theorem split (n m : Nat) : seats «rabbi-abahu» true + n * seats «rabbi-abahu» false ≠ m * seats «rabbi-abahu» false := by
  simp [seats]; omega

end Talmud.ValuationPanelSizes

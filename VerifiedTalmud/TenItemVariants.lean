import VerifiedTalmud.Catalog

namespace Talmud.TenItemVariants
open Catalog

/- SOURCE: Avodah Zarah 29a:8.
MODELING: Compare the textual list of ten with the two optional additions. Each marker is zero or one. Joint counting is a hypothetical union, not a health recommendation. -/

def inventory (nuts : Nat) (cucumbers : Nat) (total : Nat) := nuts≤1 ∧ cucumbers≤1 ∧ total=10+nuts+cucumbers

theorem variantAmbiguity (nuts : Nat) (cucumbers : Nat) (total : Nat) : inventory nuts cucumbers total → (total=11 ↔ nuts≠cucumbers) := by
  unfold inventory at *
  grind

theorem combiningLists (nuts : Nat) (cucumbers : Nat) (total : Nat) : inventory nuts cucumbers total → 11<total → nuts=1 ∧ cucumbers=1 ∧ total=12 := by
  unfold inventory at *
  grind

end Talmud.TenItemVariants

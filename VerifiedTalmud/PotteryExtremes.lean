import VerifiedTalmud.Catalog

namespace Talmud.PotteryExtremes
open Catalog
set_option autoImplicit false

def split (p : Person) (r l h : Nat) := p=«ulla» ∧ r<l ∧ r≤h ∧ h<l

theorem interval (r l h : Nat) (a : r<l) : split «ulla» r l h ↔ r≤h ∧ h+1≤l := by
  unfold split at *
  grind

theorem middle (r o l : Nat) (x : r<o) (y : o<l) : split «ulla» r l o ∧ ¬split «ulla» r l l ∧ split «ulla» r l r := by
  unfold split at *
  grind

end Talmud.PotteryExtremes

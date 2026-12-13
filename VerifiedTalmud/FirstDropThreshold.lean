import VerifiedTalmud.Catalog

namespace Talmud.FirstDropThreshold
open Catalog
set_option autoImplicit false

def pressing (p : Person) (v e s : Nat) := p=«rav-chisda» ∧ (s ≤ v ∧ 0<s ∧ v-s < e)

theorem exact (e s : Nat) (a : 0<s) (b : s≤e) : pressing «rav-chisda» e e s ∧ ¬ pressing «rav-chisda» e e 0 := by
  unfold pressing at *
  grind

theorem overage (v e s : Nat) (a : e≤v) (b : s≤v) : pressing «rav-chisda» v e s ↔ v-e < s := by
  unfold pressing at *
  grind

end Talmud.FirstDropThreshold

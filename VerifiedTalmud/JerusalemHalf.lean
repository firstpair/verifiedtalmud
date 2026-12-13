import VerifiedTalmud.Catalog

namespace Talmud.JerusalemHalf
open Catalog
set_option autoImplicit false

def years (p : Person) (h j : Nat) := p=«rebbi-isaac-b-qasasata» ∧ (h=15 ∧ h+j=80)

theorem reconcile (h j : Nat) (x : years «rebbi-isaac-b-qasasata» h j) : j=65 ∧ j+1=66 := by
  unfold years at *
  grind

theorem honor (h j r : Nat) (x : years «rebbi-isaac-b-qasasata» h j) (y : r=j+1) : h+r=81 ∧ h+r>80 := by
  unfold years at *
  grind

def layers (p : Person) (a b : Nat) := p=«rebbi-hama-the-colleague-of-the-rabbis» ∧ (a<b)

theorem order (a b : Nat) : (layers «rebbi-hama-the-colleague-of-the-rabbis» a b ∨ layers «rebbi-hama-the-colleague-of-the-rabbis» b a) ↔ a≠b := by
  unfold layers at *
  grind

theorem reverse (a b : Nat) (x : layers «rebbi-hama-the-colleague-of-the-rabbis» a b) (k : Nat) : ¬layers «rebbi-hama-the-colleague-of-the-rabbis» (b+k) a ∧ layers «rebbi-hama-the-colleague-of-the-rabbis» a (b+k) := by
  unfold layers at *
  grind

end Talmud.JerusalemHalf

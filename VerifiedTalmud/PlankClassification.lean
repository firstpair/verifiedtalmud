import VerifiedTalmud.Catalog

namespace Talmud.PlankClassification
open Catalog
set_option autoImplicit false

def plank (p : Person) (n : Nat) (a b : Prop) := p=«rav-hoshaya» ∧ ((a ↔ 3≤n) ∧ (b ↔ 24≤n))

theorem interval (n : Nat) : plank «rav-hoshaya» n True False ↔ 3≤n ∧ n≤23 := by
  unfold plank at *
  grind

theorem direction (n k : Nat) (a b : Prop) (x : plank «rav-hoshaya» n a b) (h : b) : a ∧ plank «rav-hoshaya» (n+k) True True := by
  unfold plank at *
  grind

end Talmud.PlankClassification

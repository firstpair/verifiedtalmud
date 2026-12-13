import VerifiedTalmud.Catalog

namespace Talmud.PassoverWords
open Catalog
set_option autoImplicit false

def remain (p : Person) (a b q : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (q≤a ∨ q≤b)

theorem stop (a b q : Nat) : ¬remain «rabbi-eliezer-b-hyrcanus» a b q ↔ a<q ∧ b<q := by
  unfold remain at *
  grind

theorem pool (a b q : Nat) : q≤a+b ∧ ¬remain «rabbi-eliezer-b-hyrcanus» a b q ↔ a<q ∧ b<q ∧ q-a≤b := by
  unfold remain at *
  grind

end Talmud.PassoverWords

import VerifiedTalmud.Catalog

namespace Talmud.ColorThreshold
open Catalog
set_option autoImplicit false

def comparison (p : Person) (a b w : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (a≤b ∧ b≤w)

theorem precedence (a b w : Nat) (x : comparison «rabbi-eliezer-b-hyrcanus» a b w) : a≤w ∧ b-a≤w-a := by
  unfold comparison at *
  grind

theorem window (a b : Nat) (x : a≤b) : (¬comparison «rabbi-eliezer-b-hyrcanus» a b a ↔ a<b) ∧ comparison «rabbi-eliezer-b-hyrcanus» a b b := by
  unfold comparison at *
  grind

end Talmud.ColorThreshold

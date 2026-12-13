import VerifiedTalmud.Catalog

namespace Talmud.PrayerSpring
open Catalog
set_option autoImplicit false

def first (p : Person) (h s : Nat) := p=«rabbi-chanina-b-dosa» ∧ (h<s)

theorem spring (s : Nat) : first «rabbi-chanina-b-dosa» 0 s ↔ 0<s := by
  unfold first at *
  grind

theorem margin (h s d : Nat) (x : first «rabbi-chanina-b-dosa» h s) : (first «rabbi-chanina-b-dosa» (h+d) s ↔ d<s-h) ∧ (d=s-h → ¬ first «rabbi-chanina-b-dosa» s (h+d)) := by
  unfold first at *
  grind

end Talmud.PrayerSpring

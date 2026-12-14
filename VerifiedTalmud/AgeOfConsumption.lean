import VerifiedTalmud.Catalog

namespace Talmud.AgeOfConsumption
open Catalog
set_option autoImplicit false

def revised (p : Person) (g e c t : Nat) := p=«rabbi-chiyya-b-abba» ∧ (g≤e ∧ e≤c ∧ t≤e ∧ t≤c)

theorem change (g e c t : Nat) (x : revised «rabbi-chiyya-b-abba» g e c t) : (¬(t≤g ∧ t≤c) ↔ g<t) ∧ (g<t → g<e) := by
  unfold revised at *
  grind

theorem strict (g e c t : Nat) (x : g≤e) (y : e≤c) (z : t≤g) : revised «rabbi-chiyya-b-abba» g e c t ∧ (revised «rabbi-chiyya-b-abba» 0 1 2 1 ∧ ¬(1≤(0:Nat))) := by
  unfold revised at *
  grind

end Talmud.AgeOfConsumption

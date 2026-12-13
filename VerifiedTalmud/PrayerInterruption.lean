import VerifiedTalmud.Catalog

namespace Talmud.PrayerInterruption
open Catalog
set_option autoImplicit false

def pause (p : Person) (d t : Nat) (a b : Prop) := p=«rav-ashi» ∧ (a ∧ (b ↔ t≤d))

theorem dispute (d t : Nat) (a b : Prop) (x : pause «rav-ashi» d t a b) : (a ∧ ¬b ↔ d<t) ∧ (b → a) := by
  unfold pause at *
  grind

theorem extension (d t k : Nat) (a b : Prop) (x : pause «rav-ashi» d t a b) : (pause «rav-ashi» (d+k) t a True ↔ k≥t-d) := by
  unfold pause at *
  grind

end Talmud.PrayerInterruption

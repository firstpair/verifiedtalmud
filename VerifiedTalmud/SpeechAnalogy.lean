import VerifiedTalmud.Catalog

namespace Talmud.SpeechAnalogy
open Catalog
set_option autoImplicit false

def comparison (p : Person) (k c l : Prop) := p=«rav» ∧ ((k → l) ∧ (c → l))

theorem necessity (k c l : Prop) (h : comparison «rav» k c l) (x : c) (n : ¬k) : l ∧ ¬(l → k) := by
  unfold comparison at *
  grind

theorem insufficient : comparison «rav» False False False ∧ comparison «rav» False False True := by
  unfold comparison at *
  grind

end Talmud.SpeechAnalogy

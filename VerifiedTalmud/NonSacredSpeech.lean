import VerifiedTalmud.Catalog

namespace Talmud.NonSacredSpeech
open Catalog
set_option autoImplicit false

def reading (p : Person) (l n : Prop) := p=«rav-ashi» ∧ n ∧ ¬l

theorem separate (l n : Prop) : ¬reading «rav-ashi» l n ∧ n ↔ l ∧ n := by
  unfold reading at *
  grind

theorem exclusive (l n : Prop) (a : ¬(l ↔ n)) : (reading «rav-ashi» l n ↔ n) ∧ (¬reading «rav-ashi» l n ↔ l) := by
  unfold reading at *
  grind

end Talmud.NonSacredSpeech

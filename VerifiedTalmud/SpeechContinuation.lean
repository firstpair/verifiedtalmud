import VerifiedTalmud.Catalog

namespace Talmud.SpeechContinuation
open Catalog
set_option autoImplicit false

def snare (p : Person) (i a q : Prop) := p=«rabbi-meir» ∧ ((q ↔ i ∧ ¬a))

theorem correct (i a q : Prop) (x : snare «rabbi-meir» i a q) (h : i) : q ↔ ¬a := by
  unfold snare at *
  grind

theorem contrast (i q r : Prop) (x : snare «rabbi-meir» i False q) (y : snare «rabbi-meir» i True r) : (q ∧ ¬r) ↔ i := by
  unfold snare at *
  grind

end Talmud.SpeechContinuation

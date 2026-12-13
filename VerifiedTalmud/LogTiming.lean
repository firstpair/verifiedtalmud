import VerifiedTalmud.Catalog

namespace Talmud.LogTiming
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 2:2:6.
MODELING: Model the bracketed reconstruction of Shemi’s question. Receiving Yohanan’s distinction and asking its reason can coexist. The English spelling Shammai is not used as identification. -/

def timing (p : Person) (morning : Prop) (evening : Prop) := p=«rabbi-yochanan-b-napacha» ∧ evening ∧ ¬morning

def informed (heard : Prop) (asked : Prop) := heard ∧ asked

theorem questionCompatible (morning : Prop) (evening : Prop) : evening → (¬timing «rabbi-yochanan-b-napacha» morning evening ↔ morning) := by
  unfold timing at *
  grind

theorem noIgnoranceInference (morning : Prop) (evening : Prop) (heard : Prop) (asked : Prop) : timing «rabbi-yochanan-b-napacha» morning evening → informed heard asked → ¬(asked → ¬heard) ∧ ¬morning := by
  unfold timing informed at *
  grind

end Talmud.LogTiming

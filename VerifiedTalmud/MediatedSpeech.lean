import VerifiedTalmud.Catalog

namespace Talmud.MediatedSpeech
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 7:1:3.
MODELING: Yohanan’s exceptional direct speech report and Jacob of Kefar Hanin’s distinction for mediated address. Keep the other objection separate. -/

def exceptional (p : Person) (sarah : Prop) (direct : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (direct → sarah)

def mediated (p : Person) (address : Prop) (direct : Prop) (interpreter : Prop) := p=«rebbi-jacob-from-kefar-hanan» ∧ interpreter ∧ address ∧ ¬direct

theorem noCounterexample (address : Prop) (direct : Prop) (interpreter : Prop) : mediated «rebbi-jacob-from-kefar-hanan» address direct interpreter → exceptional «rabbi-yochanan-b-napacha» False direct ∧ address := by
  unfold exceptional mediated at *
  grind

theorem missingPremise (sarah : Prop) (address : Prop) (direct : Prop) : address → ¬sarah → (¬exceptional «rabbi-yochanan-b-napacha» sarah direct ↔ (address → direct)) := by
  unfold exceptional at *
  grind

end Talmud.MediatedSpeech

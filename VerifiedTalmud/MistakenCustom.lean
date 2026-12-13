import VerifiedTalmud.Catalog

namespace Talmud.MistakenCustom
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:6:4.
MODELING: Abun’s distinction for an objectively permitted practice treated as forbidden. Restrict to mistaken belief versus knowingly adopted restraint. -/

def answer (p : Person) (knows : Prop) (asks : Prop) (released : Prop) := p=«rabbi-abun-jerusalem» ∧ (asks → (released ↔ ¬knows))

theorem recoverMotive (knows : Prop) (asks : Prop) (released : Prop) : answer «rabbi-abun-jerusalem» knows asks released → asks → (¬released ↔ knows) := by
  unfold answer at *
  grind

theorem consultationCondition (knows : Prop) (asks : Prop) : ¬asks → answer «rabbi-abun-jerusalem» knows asks True ∧ answer «rabbi-abun-jerusalem» knows asks False := by
  unfold answer at *
  grind

end Talmud.MistakenCustom

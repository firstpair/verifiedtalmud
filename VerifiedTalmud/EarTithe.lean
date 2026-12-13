import VerifiedTalmud.Catalog

namespace Talmud.EarTithe
open Catalog

/- SOURCE: Berakhot 47a:15–16.
MODELING: Lakish’s first-tithe example requires removal of the tithe’s own teruma. Model the exemption from the larger portion in the stalk case only. Do not decide Pappa’s further question here. -/

def covered (p : Person) (stalk : Prop) (ownRemoved : Prop) (greaterRemoved : Prop) := p=«rabbi-shimon-b-lakish» ∧ (ownRemoved ∧ (stalk ∨ greaterRemoved))

theorem criterion (stalk : Prop) (ownRemoved : Prop) (greaterRemoved : Prop) : covered «rabbi-shimon-b-lakish» stalk ownRemoved greaterRemoved ∧ ¬covered «rabbi-shimon-b-lakish» False ownRemoved greaterRemoved ↔ stalk ∧ ownRemoved ∧ ¬greaterRemoved := by
  unfold covered at *
  grind

theorem consequence (stalk : Prop) (ownRemoved : Prop) (greaterRemoved : Prop) (h : stalk) : covered «rabbi-shimon-b-lakish» stalk ownRemoved greaterRemoved ↔ ownRemoved := by
  unfold covered at *
  grind

end Talmud.EarTithe

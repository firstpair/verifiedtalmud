import VerifiedTalmud.Catalog

namespace Talmud.SilentAdmission
open Catalog

/- SOURCE: Yevamot 87b:20.
MODELING: In the one-witness example compare sufficiency of testimony alone with the rival account relying on silence. -/

def alone (testimony : Prop) (accepted : Prop) := testimony → accepted

def admission (testimony : Prop) (silent : Prop) (accepted : Prop) := testimony ∧ silent → accepted

theorem underdetermination (testimony : Prop) (silent : Prop) (accepted : Prop) : silent → (alone testimony accepted ↔ admission testimony silent accepted) := by
  unfold alone admission at *
  grind

theorem distinguishingObservation (testimony : Prop) (silent : Prop) (accepted : Prop) : admission testimony silent accepted ∧ ¬alone testimony accepted ↔ testimony ∧ ¬silent ∧ ¬accepted := by
  unfold alone admission at *
  grind

end Talmud.SilentAdmission

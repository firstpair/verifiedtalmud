import VerifiedTalmud.Catalog

namespace Talmud.ImpureTitheConcession
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 2:1:4.
MODELING: Consider the purity restriction on heave of the tithe. Take Rabbi Nehemiah's concession on demay to concern the disputed impure-to-impure case only. -/

def firstTest (impureSource : Prop) (impureTarget : Prop) := ¬impureSource ∨ impureTarget

def qualified (p : Person) (impureSource : Prop) (impureTarget : Prop) (doubtful : Prop) := p=«rabbi-nehemiyah» ∧ (¬impureSource ∨ impureTarget ∧ doubtful)

theorem onlyDispute (impureSource : Prop) (impureTarget : Prop) (doubtful : Prop) : firstTest impureSource impureTarget ∧ ¬qualified «rabbi-nehemiyah» impureSource impureTarget doubtful ↔ impureSource ∧ impureTarget ∧ ¬doubtful := by
  unfold firstTest qualified at *
  grind

theorem scopeOfConcession (impureSource : Prop) (impureTarget : Prop) : ¬(qualified «rabbi-nehemiyah» impureSource impureTarget True ↔ qualified «rabbi-nehemiyah» impureSource impureTarget False) ↔ impureSource ∧ impureTarget := by
  unfold qualified at *
  grind

end Talmud.ImpureTitheConcession

import VerifiedTalmud.Catalog

namespace Talmud.DamagedAnimal
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:3:6.
MODELING: Use the bracketed male restriction for Judah’s clarified exception. Test the sages’ reproductive objection separately from physical recovery. -/

def initial (permanent : Prop) := permanent

def narrow (p : Person) (permanent : Prop) (male : Prop) := p=«rabbi-yehudah-b-ilai» ∧ permanent ∧ male

def objection (fertile : Prop) := fertile

theorem restrictionEffect (permanent : Prop) (male : Prop) : initial permanent ∧ ¬narrow «rabbi-yehudah-b-ilai» permanent male ↔ permanent ∧ ¬male := by
  unfold initial narrow at *
  grind

theorem residualObjection (permanent : Prop) (male : Prop) (fertile : Prop) : narrow «rabbi-yehudah-b-ilai» permanent male ∧ objection fertile ↔ fertile ∧ male ∧ permanent := by
  unfold narrow objection at *
  grind

end Talmud.DamagedAnimal

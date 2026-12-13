import VerifiedTalmud.Catalog

namespace Talmud.SaltAndWood
open Catalog

/- SOURCE: Menachot 21b:8–12.
MODELING: Treat the wood and frankincense analogies as competing sufficient arguments for opposite funding decisions about salt. Compare each to the final covenant analogy. -/

def wood (broadUse : Prop) (publicSupply : Prop) := broadUse → publicSupply

def incense (sameVessel : Prop) (publicSupply : Prop) := sameVessel → ¬publicSupply

theorem competingAnalogies (broadUse : Prop) (sameVessel : Prop) : (∃ x : Prop, wood broadUse x ∧ incense sameVessel x) ↔ ¬(broadUse ∧ sameVessel) := by
  unfold wood incense
  constructor
  · grind
  · intro h
    exact ⟨broadUse,by grind⟩

theorem finalAllocation (broadUse : Prop) (sameVessel : Prop) (publicSupply : Prop) : publicSupply → wood broadUse publicSupply ∧ (¬incense sameVessel publicSupply ↔ sameVessel) := by
  unfold wood incense at *
  grind

end Talmud.SaltAndWood

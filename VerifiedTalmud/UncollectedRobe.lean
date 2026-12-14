import VerifiedTalmud.Catalog

namespace Talmud.UncollectedRobe
open Catalog

/- SOURCE: Yevamot 66b:8–9.
MODELING: Preserve the woman's claim and distinguish collection from control. Model Rava's result in the reported draping case with estate control as sufficient. -/

def pending (claim : Prop) (collected : Prop) := claim ∧ ¬collected

def control (collected : Prop) (estate : Prop) := ¬collected → estate

def effect (p : Person) (estate : Prop) (acquired : Prop) := p=rava ∧ (estate → acquired)

theorem compatibleClaims (claim : Prop) (collected : Prop) (estate : Prop) (acquired : Prop) : pending claim collected → control collected estate → effect rava estate acquired → acquired ∧ claim := by
  unfold pending control effect at *
  grind

theorem whatWouldBlockAcquisition (collected : Prop) (estate : Prop) (acquired : Prop) : control collected estate → effect rava estate acquired → ¬acquired → collected ∧ ¬estate := by
  unfold control effect at *
  grind

end Talmud.UncollectedRobe

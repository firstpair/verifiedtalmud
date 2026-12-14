import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalOpening
open Catalog

/- SOURCE: Sanhedrin 103a:3.
MODELING: Read Shimon's explanation reported by Yohanan as acceptance despite a barrier in the ordinary course, using an exceptional opening. -/

def interpretation (p : Person) (blocked : Prop) (opening : Prop) (accepted : Prop) := p=«shimon-bar-yochai» ∧ blocked ∧ opening ∧ accepted

def ordinary (blocked : Prop) (accepted : Prop) := blocked → ¬accepted

theorem generalizationRejected (blocked : Prop) (opening : Prop) (accepted : Prop) : interpretation «shimon-bar-yochai» blocked opening accepted → ¬ordinary blocked accepted := by
  unfold interpretation ordinary at *
  grind

theorem minimalRepair (blocked : Prop) (opening : Prop) (accepted : Prop) : interpretation «shimon-bar-yochai» blocked opening accepted → ∀ e : Prop, ((blocked ∧ ¬e → ¬accepted) ↔ e) := by
  unfold interpretation at *
  grind

end Talmud.ExceptionalOpening

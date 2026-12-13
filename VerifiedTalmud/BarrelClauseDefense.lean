import VerifiedTalmud.Catalog

namespace Talmud.BarrelClauseDefense
open Catalog

/- SOURCE: Bava Kamma 27b:2–5.
MODELING: Use the all-road case and Rava's defense as reported. Model exemption for the broken barrel and recovery for personal injury separately. A deliberate break is represented by absence of stumbling in this two-case comparison. -/

def defense (p : Person) (stumbled : Prop) (exempt : Prop) (injured : Prop) (recover : Prop) := p=rava ∧ exempt ∧ (recover ↔ stumbled ∧ injured)

def narrow (stumbled : Prop) (exempt : Prop) := exempt → stumbled

theorem whyMentionStumbling (stumbled : Prop) (exempt : Prop) (injured : Prop) (recover : Prop) : defense rava stumbled exempt injured recover → injured → (¬narrow stumbled exempt ↔ ¬recover) := by
  unfold defense narrow at *
  grind

theorem twoIndependentEffects (injured : Prop) : (defense rava True True injured True ∧ defense rava False True injured False) ↔ injured := by
  unfold defense at *
  grind

end Talmud.BarrelClauseDefense

import VerifiedTalmud.Catalog

namespace Talmud.SawdustGround
open Catalog

/- SOURCE: Moed Katan 12b:15.
MODELING: Test Rav's permission as cited to Ashi and his rejection of Abaye’s censure as a competing objection. Acceptance concerns the censure as decisive in the sawdust-only case. -/

def permission (p : Person) (needsDust : Prop) (allows : Prop) := p=rav ∧ (needsDust → allows)

def objection (p : Person) (allows : Prop) (accepts : Prop) := p=abaye ∧ (accepts → ¬allows)

theorem decisiveObjection (needsDust : Prop) (allows : Prop) (accepts : Prop) : permission rav needsDust allows → objection abaye allows accepts → needsDust → ¬accepts := by
  unfold permission objection at *
  grind

theorem necessaryRelaxation (needsDust : Prop) (accepts : Prop) : accepts → ((∃ b : Prop, permission rav needsDust b ∧ objection abaye b accepts) ↔ ¬needsDust) := by
  unfold permission objection
  intro h
  constructor
  · grind
  · intro hn
    exact ⟨False, by grind⟩

end Talmud.SawdustGround

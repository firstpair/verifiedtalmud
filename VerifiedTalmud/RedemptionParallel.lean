import VerifiedTalmud.Catalog

namespace Talmud.RedemptionParallel
open Catalog

/- SOURCE: Gittin 41b:13–17.
MODELING: Represent the half-redemption case. The analogy in the baraita is used by Rabbi's reading, with no assumption that the Rabbis accept the transfer. -/

def argument (p : Person) (money : Prop) (deed : Prop) (parallel : Prop) := p=rabi ∧ money ∧ (parallel → (money → deed))

def splitCase (money : Prop) (deed : Prop) := money ∧ ¬deed

theorem rejectingTransfer (money : Prop) (deed : Prop) (parallel : Prop) : argument rabi money deed parallel → splitCase money deed → ¬parallel := by
  unfold argument splitCase at *
  grind

theorem roleOfTheAnalogy (money : Prop) (parallel : Prop) : money → ((∀ b : Prop, argument rabi money b parallel → b) ↔ parallel) := by
  unfold argument
  intro h
  constructor
  · intro g; have z := g False; grind
  · grind

end Talmud.RedemptionParallel

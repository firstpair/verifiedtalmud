import VerifiedTalmud.Catalog

namespace Talmud.MercyObligation
open Catalog

/- SOURCE: Berakhot 12b:6–7.
MODELING: Compare the omission condemned in Rav’s report with Rava’s further requirement in a scholar’s case. Use concern only as an abstract indicator for the additional response. -/

def omission (p : Person) (able : Prop) (asked : Prop) := p=rav ∧ able ∧ ¬asked

def further (p : Person) (scholar : Prop) (concern : Prop) := p=rava ∧ scholar ∧ ¬concern

theorem residualRequirement (able : Prop) (asked : Prop) (scholar : Prop) (concern : Prop) : able → (¬omission rav able asked ∧ further rava scholar concern ↔ asked ∧ scholar ∧ ¬concern) := by
  unfold omission further at *
  grind

theorem distinctScope  : omission rav True False ∧ ¬further rava False False := by
  unfold omission further at *
  grind

end Talmud.MercyObligation

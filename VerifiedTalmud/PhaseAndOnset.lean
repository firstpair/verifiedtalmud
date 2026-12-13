import VerifiedTalmud.Catalog

namespace Talmud.PhaseAndOnset
open Catalog

/- SOURCE: Keritot 22a:10.
MODELING: Compare Yohanan's phase criterion with the onset criterion of Lakish in a single observed interval. No physical assumptions about their sequence. -/

def phase (p : Person) (flowing : Prop) := p=«rabbi-yochanan-b-napacha» ∧ flowing

def since (p : Person) (moment : Nat) (onset : Nat) := p=«rabbi-shimon-b-lakish» ∧ onset≤moment

theorem differenceByPhase (moment : Nat) (onset : Nat) (flowing : Prop) : (phase «rabbi-yochanan-b-napacha» flowing ∧ ¬since «rabbi-shimon-b-lakish» moment onset ↔ flowing ∧ moment<onset) ∧ (since «rabbi-shimon-b-lakish» moment onset ∧ ¬phase «rabbi-yochanan-b-napacha» flowing ↔ ¬flowing ∧ onset≤moment) := by
  unfold phase since at *
  grind

theorem laterAgreementNeedNotPersist (moment : Nat) (onset : Nat) (flowing : Prop) : phase «rabbi-yochanan-b-napacha» flowing → since «rabbi-shimon-b-lakish» moment onset → ∀ t : Nat, moment<t → since «rabbi-shimon-b-lakish» t onset ∧ ¬phase «rabbi-yochanan-b-napacha» False := by
  unfold phase since at *
  grind

end Talmud.PhaseAndOnset

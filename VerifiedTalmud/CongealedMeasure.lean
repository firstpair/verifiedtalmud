import VerifiedTalmud.Catalog

namespace Talmud.CongealedMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:2:4.
MODELING: Compare the preliminary liquid exclusion with one anonymous speaker's sufficient test by hypothetical congealed volume. Avoid assigning either view by name. -/

def initial (impure : Prop) := ¬impure

def potential (amount : Nat) (olive : Nat) (impure : Prop) := olive≤amount → impure

theorem whenBothCanStand (amount : Nat) (olive : Nat) (impure : Prop) : initial impure ∧ potential amount olive impure ↔ ¬impure ∧ amount<olive := by
  unfold initial potential at *
  grind

theorem boundary (amount : Nat) (olive : Nat) : amount<olive → ∀ n : Nat, (¬potential (amount+n) olive False ↔ olive-amount≤n) := by
  unfold potential at *
  grind

end Talmud.CongealedMeasure

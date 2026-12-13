import VerifiedTalmud.Catalog

namespace Talmud.SabbathEveSchedule
open Catalog

/- SOURCE: Pesachim 58a:12–13.
MODELING: Under Rava's interpretation, Rabbi Yishmael applies the ordinary schedule and is concerned about spoilage. Rabbi Akiva applies the weekday Passover-eve schedule and is not concerned. Compare the two positions, taking times as parameters and assuming no specific hours. -/

def possibilities (p : Person) (ordinary : Nat) (eve : Nat) (sabbath : Nat) (concern : Prop) := p=rava ∧ ((sabbath=ordinary ∧ concern) ∨ (sabbath=eve ∧ ¬concern))

def eveRule (p : Person) (eve : Nat) (sabbath : Nat) (concern : Prop) := p=Person.akiva ∧ sabbath=eve ∧ ¬concern

theorem timingAsEvidence (ordinary : Nat) (eve : Nat) (sabbath : Nat) (concern : Prop) : possibilities rava ordinary eve sabbath concern → ordinary≠eve → ((sabbath=ordinary ↔ concern) ∧ (sabbath=eve ↔ eveRule Person.akiva eve sabbath concern)) := by
  unfold possibilities eveRule at *
  grind

theorem limitOfTheEvidence (ordinary : Nat) (eve : Nat) (sabbath : Nat) : (possibilities rava ordinary eve sabbath True ∧ possibilities rava ordinary eve sabbath False) ↔ ordinary=eve ∧ eve=sabbath := by
  unfold possibilities at *
  grind

end Talmud.SabbathEveSchedule

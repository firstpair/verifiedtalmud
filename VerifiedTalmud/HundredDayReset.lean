import VerifiedTalmud.Catalog

namespace Talmud.HundredDayReset
open Catalog

/- SOURCE: Nazir 16a:7.
MODELING: Consider the hundred-day declaration and the two adjacent days of impurity in the Mishnah. Compare the loss of days according to the initial ruling and Eliezer. -/

def table (p : Person) (day : Nat) (ordinary : Nat) (shorter : Nat) := p=Person.eliezer ∧ ((day=100 ∧ ordinary=100 ∧ shorter=30) ∨ (day=101 ∧ ordinary=30 ∧ shorter=7))

theorem differenceDiagnosesTheDay (day : Nat) (ordinary : Nat) (shorter : Nat) : table Person.eliezer day ordinary shorter → shorter<ordinary ∧ (ordinary>shorter+30 ↔ day=100) := by
  unfold table at *
  grind

theorem crossingAtThirty (day : Nat) (ordinary : Nat) (shorter : Nat) : table Person.eliezer day ordinary shorter → (ordinary=30 ↔ day=101) ∧ (shorter=30 ↔ day=100) ∧ table Person.eliezer 100 100 30 ∧ table Person.eliezer 101 30 7 := by
  unfold table at *
  grind

end Talmud.HundredDayReset

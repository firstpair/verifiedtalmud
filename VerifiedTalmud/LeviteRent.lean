import VerifiedTalmud.Catalog

namespace Talmud.LeviteRent
open Catalog

/- SOURCE: Makkot 13a:1–3.
MODELING: Rent only. Use the same positive or zero per-city amount within each class for comparing hypothetical totals. The two accounts place the dispute in different sets. No identification of which Rav Kahana. -/

inductive Class where | six | additional
def owes (ravaReading : Bool) (p : Person) (c : Class) :=
  if ravaReading then c = .additional ∧ p = «rabbi-yehudah-b-ilai»
  else c = .additional ∨ p = «rabbi-yehudah-b-ilai»

def contrast (r : Bool) (c : Class) :=
  owes r «rabbi-yehudah-b-ilai» c ∧ ¬ owes r «rabbi-meir» c

theorem move (c : Class) : contrast true c ↔ ¬ contrast false c := by
  have e : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  cases c <;> simp [contrast,owes,e]

theorem disputed (c : Class) :
    owes true «rabbi-yehudah-b-ilai» c ∧ ¬ owes true «rabbi-meir» c ↔ c = .additional := by
  have e : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [owes,e]

def report (reader : Person) (a b first second : Nat) :=
  reader = «rava» ∧ first = 6*a ∧ second = 42*b

theorem equalSpread (a b : Nat) :
    (∃ n, report «rava» a b n n) ↔ a = 7*b := by
  simp [report]
  omega

end Talmud.LeviteRent

import VerifiedTalmud.Catalog

namespace Talmud.RefrainCounts
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 5:4:1.
MODELING: Count only distinct Hallel-style responses after Moses, one per clause under Aqiva. Nehemiah’s alternative counts zero in that category. The model does not count words or total participation. -/

def answers (p : Person) (clauses : Nat) := if p=Person.akiva then clauses else 0

theorem contrast (n : Nat) : (answers Person.akiva n ≠ answers «rabbi-nehemiyah» n) ↔ 0<n := by
  have h : «rabbi-nehemiyah» ≠ Person.akiva := by decide
  simp [answers,h] <;> omega

theorem joined (a b : Nat) : answers Person.akiva (a+b) - answers «rabbi-nehemiyah» (a+b) = answers Person.akiva a + answers Person.akiva b := by
  have h : «rabbi-nehemiyah» ≠ Person.akiva := by decide
  simp [answers,h]

end Talmud.RefrainCounts

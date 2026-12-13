import VerifiedTalmud.Catalog

namespace Talmud.CompanionAtJudgment
open Catalog

/- SOURCE: Chagigah 4b:9.
MODELING: The passage reads the plural as two, one Samuel and the other Moses. Compare that exact interpretation with a mere plural lower bound. Count others beyond Samuel and Moses. -/

def reading (p : Person) (figures : Nat) (companions : Nat) (others : Nat) := p=«moses» ∧ figures=2 ∧ figures=1+companions ∧ companions=1+others

theorem onlyCompanion (figures : Nat) (companions : Nat) (others : Nat) : reading «moses» figures companions others → companions=1 ∧ others=0 := by
  unfold reading at *
  grind

theorem weakerPlural (figures : Nat) (companions : Nat) (others : Nat) : figures=2+others → 0<others → 2≤figures ∧ ¬reading «moses» figures companions others := by
  unfold reading at *
  grind

end Talmud.CompanionAtJudgment

import VerifiedTalmud.Catalog

namespace Talmud.DoughFissures
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:5:1.
MODELING: Restrict the sample to the two fissure patterns. Only the stated liability for eating is modeled, with other conditions fixed. The earlier pale stage lies outside this domain. -/

inductive Pattern where | antennae | crossed
open Pattern
def liable (p : Person) (x : Pattern) :=
  p = «rabbi-yehudah-b-ilai» ∧ x = crossed
def sages (_ : Pattern) : Prop := True
def dispose (_ : Pattern) : Prop := True

theorem diverge (x : Pattern) :
    sages x ∧ ¬ liable «rabbi-yehudah-b-ilai» x ↔ x = antennae := by
  cases x <;> simp [sages,liable]

theorem identify (x y : Pattern) :
    (liable «rabbi-yehudah-b-ilai» x ↔ liable «rabbi-yehudah-b-ilai» y) ↔ x = y := by
  cases x <;> cases y <;> simp [liable]

theorem insufficient :
    ¬ ∃ decideBy : Prop → Prop, ∀ x,
      decideBy (dispose x) ↔ liable «rabbi-yehudah-b-ilai» x := by
  rintro ⟨f,h⟩
  have e := (h antennae).symm.trans (h crossed)
  have := (identify antennae crossed).mp e
  contradiction

end Talmud.DoughFissures

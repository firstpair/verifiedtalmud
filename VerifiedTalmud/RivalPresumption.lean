import VerifiedTalmud.Catalog

namespace Talmud.RivalPresumption
open Catalog

/- SOURCE: Yevamot 118a:6.
MODELING: Restrict Tarfon’s account to the stated priestly marriage and returning witness. Track the practical effects of treating her statement differently for herself and the rival. -/

def report (p : Person) (ownMarriage : Prop) (ownContract : Prop) (rivalMarriage : Prop) (heave : Prop) := p=«rabbi-tarfon» ∧ ownMarriage ∧ ownContract ∧ ¬rivalMarriage ∧ heave

theorem noUniformTransfer (ownMarriage : Prop) (ownContract : Prop) (rivalMarriage : Prop) (heave : Prop) : report «rabbi-tarfon» ownMarriage ownContract rivalMarriage heave → ¬(ownMarriage → rivalMarriage) := by
  unfold report at *
  grind

theorem consistentPresumption (ownMarriage : Prop) (ownContract : Prop) (rivalMarriage : Prop) (heave : Prop) : report «rabbi-tarfon» ownMarriage ownContract rivalMarriage heave → ownContract ∧ (heave ↔ ¬rivalMarriage) := by
  unfold report at *
  grind

end Talmud.RivalPresumption

import VerifiedTalmud.Catalog

namespace Talmud.BarleyHarvest
open Catalog

/- SOURCE: Jerusalem Talmud Demai 1:3:7.
MODELING: Phineas ben Yair treats the harvest as the depositors’ barley. Assume it covers the initial two seah, without guessing the yield. -/

def account (p : Person) (harvest : Nat) (returned : Nat) (gain : Nat) := p=«rabbi-pinchas-b-yair» ∧ harvest=2+gain ∧ returned=harvest

theorem principalOnly (harvest : Nat) (returned : Nat) (gain : Nat) : account «rabbi-pinchas-b-yair» harvest returned gain → (returned=2 ↔ gain=0) := by
  unfold account at *
  grind

theorem equalDivision (harvest : Nat) (returned : Nat) (gain : Nat) (share : Nat) : account «rabbi-pinchas-b-yair» harvest returned gain → returned=2*share → (share>1 ↔ gain>0) := by
  unfold account at *
  grind

end Talmud.BarleyHarvest

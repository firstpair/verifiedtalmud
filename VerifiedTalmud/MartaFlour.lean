import VerifiedTalmud.Catalog

namespace Talmud.MartaFlour
open Catalog

/- SOURCE: Gittin 56a:11.
MODELING: Represent the successive sellouts encountered by Marta’s agent in discrete time. Assuming each remaining grade is still available when reported, sellouts are strictly ordered. -/

def sellouts (p : Person) (fine : Nat) (ordinary : Nat) (coarse : Nat) (barley : Nat) := p=«marta-the-daughter-of-boethus» ∧ fine<ordinary ∧ ordinary<coarse ∧ coarse<barley

theorem elapsedMinimum (fine : Nat) (ordinary : Nat) (coarse : Nat) (barley : Nat) : sellouts «marta-the-daughter-of-boethus» fine ordinary coarse barley → fine+3≤barley := by
  unfold sellouts at *
  grind

theorem tightTiming (fine : Nat) (ordinary : Nat) (coarse : Nat) (barley : Nat) : sellouts «marta-the-daughter-of-boethus» fine ordinary coarse barley → barley=fine+3 → ordinary=fine+1 ∧ coarse=fine+2 := by
  unfold sellouts at *
  grind

end Talmud.MartaFlour

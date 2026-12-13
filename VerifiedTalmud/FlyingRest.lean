import VerifiedTalmud.Catalog

namespace Talmud.FlyingRest
open Catalog

/- SOURCE: Shabbat 4a:11–13.
MODELING: Test Rabbah’s proposed interpretation of Akiva, taking deemed rest in airspace as independent of landing dimensions. This identification is questioned immediately. -/

def rests (r p : Person) (air : Prop) (w h : Nat) := r=«rabbah-b-nachmani» ∧ p=Person.akiva ∧ (air ∨ (4≤w ∧ 4≤h))

theorem gap (w h : Nat) : rests «rabbah-b-nachmani» Person.akiva True w h ∧ ¬rests «rabbah-b-nachmani» Person.akiva False w h ↔ w<4 ∨ h<4 := by
  unfold rests at *
  grind

theorem thin (n : Nat) (k : 16≤n) : 16≤n*1 ∧ ¬rests «rabbah-b-nachmani» Person.akiva False n 1 := by
  unfold rests at *
  grind

end Talmud.FlyingRest

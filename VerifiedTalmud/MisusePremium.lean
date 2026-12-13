import VerifiedTalmud.Catalog

namespace Talmud.MisusePremium
open Catalog
set_option autoImplicit false

def due (p : Person) (principal fifth : Nat) :=
  if p = «rav-yosef-b-chiyya» then principal + fifth else principal

theorem difference (x f : Nat) : due «rav-yosef-b-chiyya» x f - due «rabbah-b-nachmani» x f = f := by
  simp [due, show «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» by decide]

theorem identifiable (x f : Nat) : due «rav-yosef-b-chiyya» x f = due «rabbah-b-nachmani» x f ↔ f = 0 := by
  simp [due, show «rabbah-b-nachmani» ≠ «rav-yosef-b-chiyya» by decide]

end Talmud.MisusePremium

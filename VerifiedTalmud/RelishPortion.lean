import VerifiedTalmud.Catalog

namespace Talmud.RelishPortion
open Catalog
set_option autoImplicit false

def enough (p : Person) (relish full stock : Nat) :=
  (if p = «rabbah-b-nachmani» then 2*relish else 2*full) ≤ stock

theorem difference (a b n : Nat) :
    enough «rabbah-b-nachmani» a b n ∧ ¬enough «rav-yosef-b-chiyya» a b n ↔ 2*a ≤ n ∧ n < 2*b := by
  simp [enough, show «rav-yosef-b-chiyya» ≠ «rabbah-b-nachmani» by decide]

theorem distinguish (a b : Nat) :
    (∃ n, enough «rabbah-b-nachmani» a b n ∧ ¬enough «rav-yosef-b-chiyya» a b n) ↔ a < b := by
  simp only [difference]
  constructor
  · rintro ⟨n,h,k⟩
    omega
  · exact fun h => ⟨2*a,by omega,by omega⟩

end Talmud.RelishPortion

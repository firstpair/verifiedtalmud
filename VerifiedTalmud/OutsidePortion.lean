import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 6b:14. Yoḥanan limits Akiva’s ruling to a partial departure.
MODEL: Positive integral portions of a most-sacred offering. Only the application to what left is tested.
-/
namespace Talmud.OutsidePortion
open Catalog

def covered (reader view : Person) (out total : Nat) :=
  reader=«rabbi-yochanan-b-napacha» ∧ view=«rabbi-akiva» ∧ 0<out ∧ out<total

theorem lastInside (x n : Nat) (h : covered «rabbi-yochanan-b-napacha» «rabbi-akiva» x n) :
    ¬covered «rabbi-yochanan-b-napacha» «rabbi-akiva» (x+1) n ↔ n-x=1 := by
  simp [covered] at *; omega

theorem possible (n : Nat) :
    (∃ x, covered «rabbi-yochanan-b-napacha» «rabbi-akiva» x n) ↔ 2≤n := by
  simp [covered]; constructor
  · rintro ⟨x,h,g⟩; omega
  · intro h; exact ⟨1,by omega,by omega⟩

end Talmud.OutsidePortion

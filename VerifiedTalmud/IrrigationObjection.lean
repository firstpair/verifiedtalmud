import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 12b:13-14. Yosef contrasts two channels and one when dividing adjoining fields.
MODEL: Restrict the objection to differing water supply. Possible seasons are indexed by natural numbers.
-/
namespace Talmud.IrrigationObjection
open Catalog

def objection (v : Person) (a b : Nat → Nat) :=
  v=«rav-yosef-b-chiyya» ∧ ∃ season, a season≠b season

theorem sameSupply (a b : Nat → Nat) :
    ¬objection «rav-yosef-b-chiyya» a b ↔ a=b := by
  simp [objection]; exact ⟨fun h => funext h,by intro e; simp [e]⟩

theorem oneObservation (n : Nat) :
    ∃ a b : Nat → Nat, a n=b n ∧ objection «rav-yosef-b-chiyya» a b := by
  exact ⟨fun _ => 0,fun x => if x=n then 0 else 1,by simp, rfl,n+1,by simp⟩

end Talmud.IrrigationObjection

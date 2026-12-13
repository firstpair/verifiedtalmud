import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:6:4. Eleazar distinguishes parapet airspace from the three-handbreadth zone on a bare roof.
MODEL: Integer height above the roof. Use strict entry below the respective boundary. Positive parapets only.
-/
namespace Talmud.RoofDescent
open Catalog

def entered (v : Person) (parapet height : Nat) :=
  v=«rabbi-elazar-b-pedat» ∧ height < (if parapet=0 then 3 else parapet)

theorem difference (p h : Nat) :
    entered «rabbi-elazar-b-pedat» p h ∧ ¬entered «rabbi-elazar-b-pedat» 0 h ↔ 3≤h ∧ h<p := by
  simp [entered]; split <;> omega

theorem uniform (p : Nat) (k : p>0) :
    (∀ h, entered «rabbi-elazar-b-pedat» p h ↔ entered «rabbi-elazar-b-pedat» 0 h) ↔ p=3 := by
  simp [entered, Nat.ne_of_gt k]; constructor
  · intro h; have x := h 2; have y := h 3; omega
  · intro e; simp [e]

end Talmud.RoofDescent

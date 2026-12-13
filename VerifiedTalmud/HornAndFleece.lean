import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 7:5:2. Eleazar son of Simeon distinguishes reservation of the horn from reservation of the fleece.
MODEL: Compare restitution totals in whole value units. The higher multiplier is four or five. No resolution of the two-buyer question.
-/
namespace Talmud.HornAndFleece
open Catalog

def payment (v : Person) (horn : Bool) (value mult : Nat) :=
  if v=«rabbi-elazar-b-shimon» ∧ horn then 2*value else mult*value

theorem gap (v m : Nat) (h : m=4 ∨ m=5) :
    let diff := payment «rabbi-elazar-b-shimon» false v m - payment «rabbi-elazar-b-shimon» true v m; 2*v≤diff ∧ diff≤3*v := by
  cases h <;> subst m <;> simp [payment] <;> omega

theorem detect (v m : Nat) (h : m=4 ∨ m=5) (p : 0<v) (b : Bool) :
    payment «rabbi-elazar-b-shimon» b v m < 4*v ↔ b=true := by
  cases b <;> cases h <;> subst m <;> simp [payment] <;> omega

end Talmud.HornAndFleece

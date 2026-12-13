import VerifiedTalmud.Catalog

namespace Talmud.TestimonyPartner
open Catalog
set_option autoImplicit false

def witness (p : Person) (n : Nat) (e t : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((e → n=1) ∧ (¬e → n=2) ∧ (t ↔ n≤1))

theorem one (n : Nat) (e t : Prop) (x : witness «rabbi-yishmael-b-elisha» n e t) : (t ↔ e) ∧ (¬t → n=2) := by
  unfold witness at *
  by_cases q : e <;> simp_all <;> omega

theorem partner (n k : Nat) (e t : Prop) (x : witness «rabbi-yishmael-b-elisha» n e t) : (n≤1+k ↔ e ∨ 0<k) ∧ (¬t → n=1+1) := by
  unfold witness at *
  by_cases q : e <;> simp_all <;> omega

end Talmud.TestimonyPartner

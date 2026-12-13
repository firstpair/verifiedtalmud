import VerifiedTalmud.Catalog

namespace Talmud.FodderDivision
open Catalog
set_option autoImplicit false

def separate (p : Person) (o t l : Prop) := p=«rabbi-meir» ∧ ((o → l) ∧ (l → o ∨ t) ∧ (t → l))

theorem diagnose (o t l a b : Prop) (x : separate «rabbi-meir» o t l) (y : separate «rabbi-meir» a t b) (h : ¬t) : (l ↔ o) ∧ ((l ↔ b) ↔ (o ↔ a)) := by
  unfold separate at *
  grind

theorem plough (o l : Prop) : (separate «rabbi-meir» o True l ∧ ¬separate «rabbi-meir» o False l) ↔ ¬o ∧ l := by
  unfold separate at *
  grind

end Talmud.FodderDivision

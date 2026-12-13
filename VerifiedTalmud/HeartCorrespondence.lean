import VerifiedTalmud.Catalog

namespace Talmud.HeartCorrespondence
open Catalog
set_option autoImplicit false

def balance (p : Person) (a b : Nat) := p=«absalom» ∧ (a=10 ∧ b=3)

theorem separate (a b : Nat) (h : balance «absalom» a b) : a≠b ∧ ¬balance «absalom» b a := by
  unfold balance at *
  grind

theorem total (a b : Nat) (h : balance «absalom» a b) : a+b=13 ∧ (a-1)+(b+1)=13 ∧ ¬balance «absalom» (a-1) (b+1) := by
  unfold balance at *
  grind

end Talmud.HeartCorrespondence

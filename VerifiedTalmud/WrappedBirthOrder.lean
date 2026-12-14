import VerifiedTalmud.Catalog

namespace Talmud.WrappedBirthOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (f s : Nat) (b : Prop) := p=«rav-pappa» ∧ ((b → s<f) ∧ (¬b → f<s))

theorem conversion (f s c : Nat) (b : Prop) (k : order «rav-pappa» f s b) (l : f<c) (m : c<s) : ¬b ∧ f+2≤s := by
  unfold order at *
  grind

theorem interval (f s : Nat) (b : Prop) (k : order «rav-pappa» f s b) (l : b) : s<f ∧ ¬(∃ c : Nat, f<c ∧ c<s) ∧ (s+1=f → ¬∃ c : Nat, s<c ∧ c<f) := by
  unfold order at *
  grind

end Talmud.WrappedBirthOrder

import VerifiedTalmud.Catalog

namespace Talmud.WeakOverMighty
open Catalog
set_option autoImplicit false

def reversal (p : Person) (w s : Nat) (f : Prop) := p=«rav» ∧ (w<s ∧ f)

theorem counter (w s : Nat) (f : Prop) (h : reversal «rav» w s f) : ¬(f → s≤w) ∧ ¬(w<s → ¬f) := by
  unfold reversal at *
  grind

theorem cycle (a b c : Nat) (f g h : Prop) (x : reversal «rav» a b f) (y : reversal «rav» b c g) : ¬reversal «rav» c a h ∧ a+2≤c := by
  unfold reversal at *
  grind

end Talmud.WeakOverMighty

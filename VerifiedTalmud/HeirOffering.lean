import VerifiedTalmud.Catalog

namespace Talmud.HeirOffering
open Catalog
set_option autoImplicit false

def pay (p : Person) (e h c : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ h=e ∧ c=0) ∨ (p=«shimon-bar-yochai» ∧ c=e ∧ h=0)

theorem invariant (e h c : Nat) (x : pay «rabbi-yehudah-b-ilai» e h c ∨ pay «shimon-bar-yochai» e h c) : h+c=e ∧ (0<h → c=0) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold pay at *
  grind

theorem split (e h c : Nat) (h₁ : 0<h) (k : 0<c) : ¬pay «rabbi-yehudah-b-ilai» e h c ∧ ¬pay «shimon-bar-yochai» e h c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold pay at *
  grind

end Talmud.HeirOffering

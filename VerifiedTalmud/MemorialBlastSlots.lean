import VerifiedTalmud.Catalog

namespace Talmud.MemorialBlastSlots
open Catalog
set_option autoImplicit false

def placement (p : Person) (r s : Prop) := r ∧ (p=«rabbi-yose-b-chalafta» ∨ (p=«rabbi-yehudah-b-ilai» ∧ ¬s))

theorem strict (r s : Prop) : (placement «rabbi-yehudah-b-ilai» r s) ↔ (placement «rabbi-yose-b-chalafta» r s ∧ ¬s) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold placement at *
  grind

theorem shortfall (n m : Nat) (s : Prop) [Decidable s] (h : placement «rabbi-yehudah-b-ilai» True s) (k : m=n+1) : n+(if s then 1 else 0)<m := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold placement at *
  grind

end Talmud.MemorialBlastSlots

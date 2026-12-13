import VerifiedTalmud.Catalog

namespace Talmud.AscentExceptions
open Catalog
set_option autoImplicit false

def report (p : Person) (n s o x : Prop) := (n ∨ s ∨ o) ∧ (p=«rabbi-yehudah-b-ilai» ∧ x ∨ p=«shimon-bar-yochai» ∧ ¬x)

theorem distinguish (n s o : Prop) : report «rabbi-yehudah-b-ilai» n s o True ∧ report «shimon-bar-yochai» n s o False ↔ n ∨ s ∨ o := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold report at *
  grind

theorem separate (p : Person) (n s o : Prop) (h : report p n s o True) (a : ¬n) (b : ¬s) : o ∧ p=«rabbi-yehudah-b-ilai» ∧ ¬report «shimon-bar-yochai» n s o True := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold report at *
  grind

end Talmud.AscentExceptions

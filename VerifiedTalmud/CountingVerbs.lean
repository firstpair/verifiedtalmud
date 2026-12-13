import VerifiedTalmud.Catalog

namespace Talmud.CountingVerbs
open Catalog
set_option autoImplicit false

def panel (p : Person) (v n : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ n=5+v+v) ∨ (p=«shimon-bar-yochai» ∧ n=3+v+v)

theorem gap (v a b : Nat) (h : panel «rabbi-yehudah-b-ilai» v a) (k : panel «shimon-bar-yochai» v b) : a=b+2 ∧ a+b=8+4*v := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold panel at *
  grind

theorem excess (a b : Nat) (h : panel «rabbi-yehudah-b-ilai» 2 a) (k : panel «shimon-bar-yochai» 2 b) : a=9 ∧ b=7 ∧ panel «rabbi-yehudah-b-ilai» 0 (a-4) ∧ panel «shimon-bar-yochai» 0 (b-4) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold panel at *
  grind

end Talmud.CountingVerbs

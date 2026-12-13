import VerifiedTalmud.Catalog

namespace Talmud.BoardCubit
open Catalog
set_option autoImplicit false

def measure (speaker subjectName : Person) (b h : Nat) := speaker=«rav» ∧ subjectName=«moses» ∧ h=10*b

theorem different (b h a : Nat) (x : measure «rav» «moses» b h) (y : h=3*a) (z : 0<b) : 3*b<a ∧ a<4*b := by
  have distinct : «rav» ≠ «moses» := by decide
  unfold measure at *
  grind

theorem integral (b h a : Nat) (x : measure «rav» «moses» b h) (y : h=3*a) : b % 3=0 ∧ a % 10=0 := by
  unfold measure at x
  omega

end Talmud.BoardCubit

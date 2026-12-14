import VerifiedTalmud.Catalog

namespace Talmud.SaltDeposit
open Catalog
set_option autoImplicit false

def amount (p : Person) (d t q : Nat) := p=«rav-hiyya-b-yosef» ∧ q=d ∨ p=«rabbi-yochanan-b-napacha» ∧ q=t

theorem gap (d t a b : Nat) (x : amount «rav-hiyya-b-yosef» d t a) (y : amount «rabbi-yochanan-b-napacha» d t b) (z : d<t) : a<b ∧ b-a=t-d := by
  have distinct : «rav-hiyya-b-yosef» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold amount at *
  grind

theorem half (d t a b : Nat) (x : amount «rav-hiyya-b-yosef» d t a) (y : amount «rabbi-yochanan-b-napacha» d t b) : b-a>a ↔ 2*d<t := by
  have distinct : «rav-hiyya-b-yosef» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold amount at *
  grind

end Talmud.SaltDeposit

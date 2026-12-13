import VerifiedTalmud.Catalog

namespace Talmud.OxResale
open Catalog
set_option autoImplicit false

def voidSale (p : Person) (a b : Nat) (v : Prop) := a=b ∧ (p=«rav» ∧ v ∨ p=«shmuel-(amora)» ∧ ¬v)

theorem tie (a b : Nat) (v : Prop) (h : voidSale «rav» a b v) : voidSale «shmuel-(amora)» a b (¬v) ∧ ¬voidSale «shmuel-(amora)» a b v := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold voidSale at *
  grind

theorem price (a b : Nat) (v : Prop) (h : voidSale «shmuel-(amora)» a b v) (k : Nat) : voidSale «rav» (a+k) b (¬v) ↔ k=0 := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold voidSale at *
  grind

end Talmud.OxResale

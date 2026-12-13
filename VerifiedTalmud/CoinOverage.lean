import VerifiedTalmud.Catalog

namespace Talmud.CoinOverage
open Catalog
set_option autoImplicit false

def restore (p : Person) (n r g : Nat) (e : Prop) := p=«rav-nachman-b-yaakov» ∧ ((e → r=n ∧ g=0) ∧ (¬e → r=0 ∧ g=n))

theorem exclusive (n r g : Nat) (e : Prop) (x : restore «rav-nachman-b-yaakov» n r g e) (h : n>0) : r+g=n ∧ (r>0 ↔ e) ∧ (g>0 ↔ ¬e) := by
  unfold restore at *
  by_cases he : e <;> simp_all <;> omega

theorem split (n r g : Nat) (e : Prop) (x : restore «rav-nachman-b-yaakov» n r g e) : (r=g ↔ n=0) ∧ (r≤n ∧ g≤n) := by
  unfold restore at *
  by_cases he : e <;> simp_all <;> omega

end Talmud.CoinOverage

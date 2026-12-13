import VerifiedTalmud.Catalog

namespace Talmud.WalledReader
open Catalog
set_option autoImplicit false

def date (p : Person) (w r : Prop) (h l x : Nat) := p=«rabbi-yudan» ∧ w ∧ l<h ∧ (r → x=h) ∧ (¬r → x=l)

theorem infer (w r : Prop) (h l x : Nat) (a : date «rabbi-yudan» w r h l x) : (x<h ↔ ¬r) ∧ (x=l ↔ ¬r) := by
  unfold date at *
  grind

theorem reversal (w r s : Prop) (h l x y : Nat) (a : date «rabbi-yudan» w r h l x) (b : date «rabbi-yudan» w s h l y) : (x<y ↔ ¬r ∧ s) ∧ (x=y ↔ (r ↔ s)) := by
  unfold date at *
  by_cases ar : r <;> by_cases bs : s <;> grind

end Talmud.WalledReader

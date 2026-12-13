import VerifiedTalmud.Catalog

namespace Talmud.EqualNames
open Catalog
set_option autoImplicit false

def totals (p : Person) (m f v : Nat) := p=«rebbi-yudan-b-rebbi-aivu» ∧ v=m+50+8+f ∨ p=«rabbi-yehoshua-b-levi» ∧ v=90+m+8

theorem equality (m f v w : Nat) (x : totals «rebbi-yudan-b-rebbi-aivu» m f v) (y : totals «rabbi-yehoshua-b-levi» m f w) : v=w ↔ f=40 := by
  have distinct : «rebbi-yudan-b-rebbi-aivu» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold totals at *
  grind

theorem standard (v w : Nat) (x : totals «rebbi-yudan-b-rebbi-aivu» 40 40 v) (y : totals «rabbi-yehoshua-b-levi» 40 40 w) : v=138 ∧ v=w := by
  have distinct : «rebbi-yudan-b-rebbi-aivu» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold totals at *
  grind

end Talmud.EqualNames

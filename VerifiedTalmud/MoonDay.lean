import VerifiedTalmud.Catalog

namespace Talmud.MoonDay
open Catalog
set_option autoImplicit false

def exclusive (m l s : Prop) := (m ∧ l ∧ ¬s)

theorem seasons (m l s : Prop) (x : s) : ¬exclusive m l s ∧ ¬exclusive True l s := by
  unfold exclusive at *
  grind

theorem joint (m l : Prop) (x : m ∧ l) : exclusive m l False ∧ ¬exclusive m l True := by
  unfold exclusive at *
  grind

end Talmud.MoonDay

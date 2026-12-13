import VerifiedTalmud.Catalog

namespace Talmud.TwinAuthorization
open Catalog
set_option autoImplicit false

def authorize (p : Person) (r m : Prop) := p=«rabbi-yannai» ∧ r ∧ m

theorem change (r m : Prop) : m ∧ ¬authorize «rabbi-yannai» r m ↔ m ∧ ¬r := by
  unfold authorize at *
  grind

theorem preserved (r m : Prop) (h : authorize «rabbi-yannai» r m) : ¬authorize «rabbi-yannai» False m ∧ r := by
  unfold authorize at *
  grind

end Talmud.TwinAuthorization

import VerifiedTalmud.Catalog

namespace Talmud.FieldBenefit
open Catalog
set_option autoImplicit false

def views (p : Person) (b j a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (j ∧ (a ↔ ¬b))

theorem gap (b j a : Prop) (h : views «rabbi-yehudah-b-ilai» b j a) : (j ∧ ¬a) ↔ b := by
  unfold views at *
  grind

theorem baseline (b j a : Prop) (h : views «rabbi-yehudah-b-ilai» b j a) (e : a) : ¬b ∧ views «rabbi-yehudah-b-ilai» (¬b) j (¬a) := by
  unfold views at *
  grind

end Talmud.FieldBenefit

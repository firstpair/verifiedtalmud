import VerifiedTalmud.Catalog

namespace Talmud.OvernightBridge
open Catalog
set_option autoImplicit false

def bridge (p : Person) (m f b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((m → f) ∧ (f → b))

theorem overnight (m f b : Prop) (x : bridge «rabbi-yehudah-b-ilai» m f b) (y : m) : b ∧ f := by
  unfold bridge at *
  grind

theorem failure (m f b : Prop) (x : bridge «rabbi-yehudah-b-ilai» m f b) (y : ¬b) : ¬f ∧ ¬m := by
  unfold bridge at *
  grind

end Talmud.OvernightBridge

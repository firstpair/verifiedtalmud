import VerifiedTalmud.Catalog

namespace Talmud.ZechariahFuture
open Catalog
set_option autoImplicit false

def periods (p : Person) (h z f : Nat) := p=«rav-yosef-b-chiyya» ∧ (h<z ∧ z<f)

theorem anachronism (h z f : Nat) (x : periods «rav-yosef-b-chiyya» h z f) : h<f ∧ h+2≤f ∧ f≠h := by
  unfold periods at *
  grind

theorem gap (h z f : Nat) (x : periods «rav-yosef-b-chiyya» h z f) : f-h=(f-z)+(z-h) ∧ z-h<f-h := by
  unfold periods at *
  grind

end Talmud.ZechariahFuture

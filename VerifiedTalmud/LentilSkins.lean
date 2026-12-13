import VerifiedTalmud.Catalog

namespace Talmud.LentilSkins
open Catalog
set_option autoImplicit false

def volume (p : Person) (food skins : Nat) (cooked : Prop) [Decidable cooked] :=
  food + if p = «rabbi-yehudah-b-ilai» ∧ cooked then skins else 0

theorem pivotal (f s t : Nat) (c : Prop) [Decidable c] :
    f < t ∧ t ≤ volume «rabbi-yehudah-b-ilai» f s c ↔ c ∧ f < t ∧ t-f ≤ s := by
  by_cases h : c <;> simp [volume,h] <;> omega

theorem pooling (a b x y : Nat) :
    volume «rabbi-yehudah-b-ilai» (a+b) (x+y) True =
    volume «rabbi-yehudah-b-ilai» a x True + volume «rabbi-yehudah-b-ilai» b y True := by
  simp [volume]
  omega

end Talmud.LentilSkins

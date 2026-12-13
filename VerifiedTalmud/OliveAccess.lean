import VerifiedTalmud.Catalog

namespace Talmud.OliveAccess
open Catalog
set_option autoImplicit false

def released (p : Person) (value : Nat) := p = «rabbi-yehudah-b-ilai» ∧ value ≤ 4

theorem loss (v d : Nat) :
    ¬released «rabbi-yehudah-b-ilai» v ∧ released «rabbi-yehudah-b-ilai» (v-d) ↔ 4 < v ∧ v-4 ≤ d := by
  simp [released]
  omega

theorem rain_insufficient :
    ¬∃ rule : Bool → Prop, ∀ v, released «rabbi-yehudah-b-ilai» v ↔ rule true := by
  rintro ⟨rule,h⟩
  have low := h 4
  have high := h 5
  simp [released] at low high
  exact high low

end Talmud.OliveAccess

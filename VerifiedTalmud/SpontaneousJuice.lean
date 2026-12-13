import VerifiedTalmud.Catalog

namespace Talmud.SpontaneousJuice
open Catalog
set_option autoImplicit false

def available (p : Person) (forFood spontaneous : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ forFood ∧ spontaneous

theorem pooling (a b x y : Prop) :
    available «rabbi-yehudah-b-ilai» (a ∧ b) (x ∧ y) ↔
    available «rabbi-yehudah-b-ilai» a x ∧ available «rabbi-yehudah-b-ilai» b y := by
  unfold available
  grind

theorem cross_error :
    ∃ a b x y : Prop, available «rabbi-yehudah-b-ilai» (a ∨ b) (x ∨ y) ∧
      ¬available «rabbi-yehudah-b-ilai» a x ∧ ¬available «rabbi-yehudah-b-ilai» b y := by
  refine ⟨True, False, False, True, ?_⟩
  simp [available]

end Talmud.SpontaneousJuice

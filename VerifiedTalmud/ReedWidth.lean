import VerifiedTalmud.Catalog

namespace Talmud.ReedWidth
open Catalog
set_option autoImplicit false

/- Apply the passage's conventional three-to-one test, not an exact
   Euclidean identity. Quantities are in a shared subdivision. -/
def widthOnly (p : Person) (circumference unit : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ 3*unit ≤ circumference

theorem shortfall (c u k : Nat) :
    widthOnly «rabbi-yehudah-b-ilai» (c+k) u ↔ 3*u-c ≤ k := by
  simp [widthOnly]
  omega

theorem material (u : Nat) :
    ¬∃ decideStrength : Nat → Prop, ∀ c, widthOnly «rabbi-yehudah-b-ilai» c u →
      ∀ strong : Prop, decideStrength c ↔ strong := by
  rintro ⟨f,h⟩
  have rule := h (3*u) ⟨rfl,by omega⟩
  exact (rule False).mp ((rule True).mpr trivial)

theorem sharp (u : Nat) (h : 0 < u) :
    ¬widthOnly «rabbi-yehudah-b-ilai» (3*u-1) u ∧
    widthOnly «rabbi-yehudah-b-ilai» (3*u+1) u := by simp [widthOnly]; omega

end Talmud.ReedWidth

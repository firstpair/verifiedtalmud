import VerifiedTalmud.Catalog

namespace Talmud.MixedDates
open Catalog
set_option autoImplicit false

/- The unit is one olive. Only the size test on two solid lots is at issue. -/
def fits (p : Person) (a b unit : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ max a b ≤ unit

theorem each_lot (a b u : Nat) :
    fits «rabbi-yochanan-b-napacha» a b u ↔ a ≤ u ∧ b ≤ u := by
  unfold fits
  simp
  omega

theorem subdivide (a b c u : Nat) :
    fits «rabbi-yochanan-b-napacha» (a+b) c u →
    fits «rabbi-yochanan-b-napacha» a c u ∧ fits «rabbi-yochanan-b-napacha» b c u := by
  simp only [each_lot]
  omega

theorem average_insufficient (u : Nat) (h : 1 < u) :
    ∃ a b, 0 < a ∧ 0 < b ∧ a+b = 2*u ∧
      ¬fits «rabbi-yochanan-b-napacha» a b u := by
  refine ⟨u-1,u+1,?_⟩
  rw [each_lot]
  omega

end Talmud.MixedDates

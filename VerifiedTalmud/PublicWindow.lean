import VerifiedTalmud.Catalog

namespace Talmud.PublicWindow
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:12:2.
MODELING: Read the dimensions in the window example as minima for a qualifying opening. Use positive integral scale per unit and hold the additional roof, closure and location conditions fixed. No statement about a separate doorway. -/

def window (via teacher : Person) (s a b h : Nat) :=
  via=«rabbi-abahu» ∧ teacher=«rabbi-yose-b-chanina» ∧ 4*s≤a ∧ 4*s≤b ∧ 10*s≤h

theorem smaller (s a b h : Nat) :
    window «rabbi-abahu» «rabbi-yose-b-chanina» s a b h ↔ 4*s≤min a b ∧ 10*s≤h := by
  simp [window]
  omega

theorem growth (s a b h k : Nat) :
    window «rabbi-abahu» «rabbi-yose-b-chanina» s (a+k) (b+k) (h+k) ↔
    max (4*s-min a b) (10*s-h) ≤ k := by
  rw [smaller]
  omega

theorem planArea :
    ¬∃ f : Nat → Prop, ∀ a b, f (a*b) ↔ window «rabbi-abahu» «rabbi-yose-b-chanina» 1 a b 10 := by
  rintro ⟨f,h⟩
  have x := h 4 4
  have y := h 2 8
  simp [window] at x y
  contradiction

end Talmud.PublicWindow

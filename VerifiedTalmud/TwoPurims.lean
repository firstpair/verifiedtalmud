import VerifiedTalmud.Catalog

namespace Talmud.TwoPurims
open Catalog
set_option autoImplicit false

def barred (p : Person) (day : Nat) :=
  p = «rava» ∧ (day = 14 ∨ day = 15)

theorem other_day (localDay : Nat) (h : localDay = 14 ∨ localDay = 15) :
    ∀ d, (barred «rava» d ∧ d ≠ localDay) ↔ d + localDay = 29 := by
  intro d
  simp [barred]
  omega

theorem planting :
    barred «rava» 14 ∧ (14 : Nat) ≠ 15 ∧
    ¬(∀ day, barred «rava» day → day = 15) := by
  exact ⟨⟨rfl,.inl rfl⟩,by decide,fun h => (by decide : (14 : Nat) ≠ 15) (h 14 ⟨rfl,.inl rfl⟩)⟩

end Talmud.TwoPurims

import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 65a:7-8. Rava’s accompanying-spouse qualification is challenged through Hannah and distinguished by Rav Huna’s guest rule.
MODEL: Represent just the ground for setting aside the concern. Contrast physical accompaniment with the additional guest condition in the response.
-/
namespace Talmud.GuestPresenceObjection
open Catalog

def test (v : Person) (h g : Prop) := h ∧ (v=«rava» ∨ v=«rav-huna» ∧ ¬g)

theorem criterion (h g : Prop) :
    test «rava» h g ∧ ¬test «rav-huna» h g ↔ h ∧ g := by
  simp [test,«rava»,«rav-huna»] at * <;> grind

theorem boundary (h g : Prop) (q : test «rava» h g) :
    (test «rav-huna» h g ↔ ¬test «rav-huna» h (¬g)) ∧ ¬test «rav-huna» (¬h) g := by
  simp [test,«rava»,«rav-huna»] at * <;> grind

end Talmud.GuestPresenceObjection

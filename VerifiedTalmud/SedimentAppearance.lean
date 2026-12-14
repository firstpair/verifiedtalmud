import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 82a:3-5. Rabbi Yohanan distinguishes exposed growth from roots before the objection about silt.
MODEL: Use positive clearance above the current soil as the visibility proxy. Later burial can alter appearance without deciding original ownership.
-/
namespace Talmud.SedimentAppearance
open Catalog

def test (v : Person) (h s : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (s<h)

theorem criterion (h s d : Nat) :
    test «rabbi-yochanan-b-napacha» h s ∧ ¬test «rabbi-yochanan-b-napacha» h (s+d) ↔ s<h ∧ h-s≤d := by
  simp [test] at * <;> grind

theorem boundary (h s k : Nat) (q : test «rabbi-yochanan-b-napacha» h s) :
    test «rabbi-yochanan-b-napacha» (h+k) (s+k) ∧ (¬test «rabbi-yochanan-b-napacha» h (s+k) → h-s≤k) := by
  simp [test] at * <;> grind

end Talmud.SedimentAppearance

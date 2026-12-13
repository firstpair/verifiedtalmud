import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 28b:15. Zeira participates in a dispute between abandoning one’s guard for pilgrimage and removing the roadblocks. The two views are unattributed individually.
MODEL: Keep both proposed explanations open under the report. No assumption that a personal departure removed every barrier.
-/
namespace Talmud.AbijahPilgrimageReadings
open Catalog

def test (v : Person) (left ascended removed : Prop) := v=«rav-zera» ∧ (left ∧ ascended ∨ removed)

theorem criterion (l a r : Prop) :
    test «rav-zera» l a r ∧ ¬test «rav-zera» l False r ↔ l ∧ a ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (l a : Prop) :
    (test «rav-zera» l a False ↔ test «rav-zera» l a True) ↔ l ∧ a := by
  simp [test] at * <;> grind

end Talmud.AbijahPilgrimageReadings

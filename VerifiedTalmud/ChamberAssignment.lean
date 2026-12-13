import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 19a:1-7. Rav Pappa gives two named chambers on opposite sides. The cited evidence locates one north and another near the southern Water Gate.
MODEL: Test the directional constraint alone before assigning the names. North is represented by truth.
-/
namespace Talmud.ChamberAssignment
open Catalog

def test (v : Person) (parhedrin avtinas : Prop) := v=«rav-pappa» ∧ ((parhedrin ∧ ¬avtinas) ∨ (avtinas ∧ ¬parhedrin))

theorem determine (p a : Prop) :
    test «rav-pappa» p a ↔ (a ↔ ¬p) := by
  simp [test] at * <;> grind

theorem underdetermined (p : Prop) :
    (∃ a, test «rav-pappa» p a) ∧ (∃ a, test «rav-pappa» (¬p) a) := by
  exact ⟨⟨¬p,(determine ..).mpr Iff.rfl⟩,⟨¬¬p,(determine ..).mpr Iff.rfl⟩⟩

end Talmud.ChamberAssignment

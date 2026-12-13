import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:1:9. Yose ben Abun limits the plank concession to drawing water. The ensuing cases distinguish arrival or loss of water after Sabbath enters.
MODEL: Compare status fixed at entry with a current-water test, separately from actual feasibility of drawing.
-/
namespace Talmud.WellSabbathOpening
open Catalog

def test (v : Person) (fixed draw initial current : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ draw ∧ (fixed ∧ initial ∨ ¬fixed ∧ current)

theorem criterion (d i c : Prop) :
    test «rebbi-yose-b-rebbu-abun» True d i c ∧ ¬test «rebbi-yose-b-rebbu-abun» False d i c ↔ d ∧ i ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (d i c : Prop) :
    test «rebbi-yose-b-rebbu-abun» False d i c ∧ ¬test «rebbi-yose-b-rebbu-abun» True d i c ↔ d ∧ ¬i ∧ c := by
  simp [test] at * <;> grind

end Talmud.WellSabbathOpening

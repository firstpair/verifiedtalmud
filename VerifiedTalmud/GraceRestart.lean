import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 49b:5. Sheila's restart and Huna's short insertion.
MODEL: only omitted Sabbath or Festival mention at the two stages
distinguished by the rejoinder. No other errors are included.
-/
namespace Talmud.GraceRestart
open Catalog

def repair (teacher : Person) (begun : Prop) :=
  (teacher = «rabbi-sheila» ∧ begun) ∨ (teacher = «rav-huna» ∧ ¬begun)

theorem exclusive (b : Prop) :
    repair «rabbi-sheila» b ↔ ¬repair «rav-huna» b := by
  simp [repair,«rabbi-sheila»,«rav-huna»]

theorem compatible (b c : Prop) :
    (repair «rabbi-sheila» b ∧ repair «rav-huna» c) ↔ b ∧ ¬c := by
  simp [repair,«rabbi-sheila»,«rav-huna»]

theorem stageRequired :
    ¬∃ f : Prop → Prop, ∀ b, f True ↔ repair «rabbi-sheila» b := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  simp [repair,«rabbi-sheila»,«rav-huna»] at a b
  exact b a

end Talmud.GraceRestart

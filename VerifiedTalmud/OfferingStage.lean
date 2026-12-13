import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:9:3. Jonah and Yose on lesser sancta before and after sprinkling. Avin cites an early-stage case in support of Yose.
MODEL: Liability on the ground of lay status alone, restricted to this category. Avoid the divergent opening of the English Mishnah.
-/
namespace Talmud.OfferingStage
open Catalog

def applies (v : Person) (before : Prop) :=
  v = «rabbi-yose-b-zevida» ∧ before

theorem diagnostic (b : Prop) :
    (applies «rabbi-yose-b-zevida» b ↔ applies «rabbi-yonah» b) ↔ ¬ b := by
  simp [applies, «rabbi-yose-b-zevida», «rabbi-yonah»]

theorem evidence (v : Person)
    (pre : applies v True) : ∀ b, applies v b ↔ applies «rabbi-yose-b-zevida» b := by
  rw [pre.1]
  simp [applies]

theorem lateOnly :
    ¬ applies «rabbi-yonah» False ∧ ¬ applies «rabbi-yose-b-zevida» False ∧
    (∃ b, applies «rabbi-yose-b-zevida» b ∧ ¬ applies «rabbi-yonah» b) := by
  refine ⟨by simp [applies], by simp [applies], True, ?_⟩
  simp [applies, «rabbi-yose-b-zevida», «rabbi-yonah»]

end Talmud.OfferingStage

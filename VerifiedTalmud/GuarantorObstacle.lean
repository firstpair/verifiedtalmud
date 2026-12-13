import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 174b:11. Moshe bar Atzrei's guarantee in 174b:9, Rava's objection, Abaye's response and the new fact in 174b:11.
MODEL: Only two obstacles to the proposed remarriage. No ruling about financial recovery.
-/
namespace Talmud.GuarantorObstacle
open Catalog

def passes (guarantor : Person) (vow priest : Prop) :=
  guarantor = «moshe-b-atzrei» ∧ ¬ vow ∧ ¬ priest

theorem change (p : Prop) :
    (passes «moshe-b-atzrei» False p ∧ ¬ passes «moshe-b-atzrei» True p) ↔ ¬ p := by
  simp [passes]

theorem decisive (p : Prop) :
    (∀ v, ¬ passes «moshe-b-atzrei» v p) ↔ p := by
  constructor
  · intro h
    simpa [passes] using h False
  · intro h v; simp [passes,h]

end Talmud.GuarantorObstacle

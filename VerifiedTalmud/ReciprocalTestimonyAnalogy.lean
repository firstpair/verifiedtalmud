import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 34b:10-11. Two proposed grounds for Rabbi Shimon’s liability ruling for a self-administered oath of testimony.
MODEL: Given liability for a self-sworn deposit oath and externally administered testimony oath, compare the consequences for self-sworn testimony and externally administered deposit. The reciprocal transfer is the objector’s proposal.
-/
namespace Talmud.ReciprocalTestimonyAnalogy
open Catalog

def test (v : Person) (g s t : Prop) := v=«shimon-bar-yochai» ∧ (s ∧ (g → t))

theorem criterion (s t : Prop) :
    test «shimon-bar-yochai» False s t ∧ ¬test «shimon-bar-yochai» True s t ↔ s ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (s t : Prop) :
    (test «shimon-bar-yochai» True s t ↔ test «shimon-bar-yochai» False s t) ↔ (s → t) := by
  simp [test] at * <;> grind

end Talmud.ReciprocalTestimonyAnalogy

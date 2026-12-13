import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 82a:17-20. Rabbi Yose HaGelili argues in both directions about whether one cup disqualifies its fellow.
MODEL: Read the proposed inference as transfer from inward to outward disqualification. The Rabbis invoke the wording to block it.
-/
namespace Talmud.BloodTransferContrapositive
open Catalog

def test (v : Person) (i o : Prop) := v=«rabbi-yose-hagelili» ∧ (i → o)

theorem criterion (i o : Prop) :
    test «rabbi-yose-hagelili» i o ↔ (¬o → ¬i) := by
  simp [test] at * <;> grind

theorem boundary (i o : Prop) :
    ¬test «rabbi-yose-hagelili» i o ↔ i ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.BloodTransferContrapositive

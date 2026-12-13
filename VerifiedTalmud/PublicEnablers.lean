import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:4:2. Rabbi Ila’s explanation distinguishes the offering itself from enabling materials such as the donated wood and garment.
MODEL: Require public transfer in the two examples. Compare a permissive position on the offering itself with the restricted position.
-/
namespace Talmud.PublicEnablers
open Catalog

def test (v : Person) (t e p : Prop) := v=«rabbi-ila-jerusalem» ∧ (t ∧ (e ∨ p))

theorem criterion (t e : Prop) :
    test «rabbi-ila-jerusalem» t e True ∧ ¬test «rabbi-ila-jerusalem» t e False ↔ t ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    test «rabbi-ila-jerusalem» t e True ∧ test «rabbi-ila-jerusalem» t e False ↔ t ∧ e := by
  simp [test] at * <;> grind

end Talmud.PublicEnablers

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 5:2:9. The inference that bending counts as uprooting is challenged by Rabbi Ila’s proposal of prior actual uprooting.
MODEL: Assume only these two explanations for successful early fixation of the crop year.
-/
namespace Talmud.ArumBendingInference
open Catalog

def test (v : Person) (b u o : Prop) := v=«rabbi-ila-jerusalem» ∧ (o → b ∨ u)

theorem criterion (b u : Prop) (h : test «rabbi-ila-jerusalem» b u True) :
    (¬u → b) ∧ (¬b → u) := by
  simp [test] at * <;> grind

theorem boundary (u : Prop) :
    test «rabbi-ila-jerusalem» False u True ∧ test «rabbi-ila-jerusalem» True u True ↔ u := by
  simp [test] at * <;> grind

end Talmud.ArumBendingInference

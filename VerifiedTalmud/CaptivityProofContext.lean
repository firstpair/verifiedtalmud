import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 27a:4-5. Rav Shmuel bar Isaac resolves two apparent monetary-detention rulings by distinguishing the prevailing authority.
MODEL: Limit the explanation to the two cases under review. Treat corroboration as sufficient under either context and necessary in the unfavorable context.
-/
namespace Talmud.CaptivityProofContext
open Catalog

def test (v : Person) (a e : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ (a ∨ e)

theorem criterion (a e : Prop) :
    test «rabbi-shmuel-b-yitzhak» a e ∧ ¬test «rabbi-shmuel-b-yitzhak» (¬a) e ↔ a ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-shmuel-b-yitzhak» a False ∧ ¬test «rabbi-shmuel-b-yitzhak» b False ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.CaptivityProofContext

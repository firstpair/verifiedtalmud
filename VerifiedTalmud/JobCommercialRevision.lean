import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 112a:11. Rav Pappa’s partnership advice is broadened by the discussion using Rav Samuel bar Isaac’s teaching about Job.
MODEL: Model a proposed activity as partnership, purchase or sale, allowing combinations. The second reading is the discussion’s extension and not attributed as business advice to Rav Samuel.
-/
namespace Talmud.JobCommercialRevision
open Catalog

def test (v w : Person) (p b s e : Prop) := v=«rav-pappa» ∧ w=«rabbi-shmuel-b-yitzhak» ∧ ((p ∨ b ∨ s) ∧ ((b ∨ s) → e))

theorem criterion (p b s : Prop) :
    test «rav-pappa» «rabbi-shmuel-b-yitzhak» p b s True ∧ ¬test «rav-pappa» «rabbi-shmuel-b-yitzhak» p b s False ↔ b ∨ s := by
  simp [test,«rav-pappa»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem boundary (p b s : Prop) :
    test «rav-pappa» «rabbi-shmuel-b-yitzhak» p b s False ↔ p ∧ ¬b ∧ ¬s := by
  simp [test,«rav-pappa»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.JobCommercialRevision

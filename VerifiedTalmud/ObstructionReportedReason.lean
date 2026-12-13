import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 108a:15. Rav Yehuda transmits Shmuel’s distinction between citing one’s husband and rejecting unsuitable suitors.
MODEL: Hold refusal fixed and restrict to exclusive explanations. The husband flag is h, unsuitable alternatives u, and a denotes attribution of the obstruction to him. Mixed motives are left unclassified.
-/
namespace Talmud.ObstructionReportedReason
open Catalog

def test (v w : Person) (h u a : Prop) := v=«rav-yehudah-b-yechezkel» ∧ w=«shmuel-(amora)» ∧ ((h ∧ ¬u ∧ a) ∨ (¬h ∧ u ∧ ¬a))

theorem criterion (h u a : Prop) (q : test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h u a) :
    (a ↔ h) ∧ (¬a ↔ u) ∧ ¬test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h u (¬a) := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

theorem boundary (h u : Prop) :
    test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h u True ∨ test «rav-yehudah-b-yechezkel» «shmuel-(amora)» h u False ↔ ¬(h ↔ u) := by
  simp [test,«rav-yehudah-b-yechezkel»,«shmuel-(amora)»] at * <;> grind

end Talmud.ObstructionReportedReason

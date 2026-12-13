import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 27b:1-5. Rabbi Yirmeya and Rabbi Yona transmit differently scoped rulings about avoiding transactions.
MODEL: For a sufficiently large disparity test nullification rather than ordinary compensation. Compare the land-only reading and the reading extending from consecrated property to land a fortiori. The alternatives refer to the reported scopes.
-/
namespace Talmud.LandNullificationReports
open Catalog

def test (v : Person) (l h : Prop) := v=«rabbi-yirmeyah» ∧ l ∧ ¬h ∨ v=«rabbi-yonah» ∧ (h ∨ l)

theorem criterion (l h : Prop) :
    test «rabbi-yonah» l h ∧ ¬test «rabbi-yirmeyah» l h ↔ h := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yonah»] at * <;> grind

theorem boundary (l h : Prop) :
    test «rabbi-yirmeyah» l h → test «rabbi-yonah» l h ∧ ¬test «rabbi-yirmeyah» (¬l) h ∧ ¬test «rabbi-yonah» (¬l) h := by
  simp [test,«rabbi-yirmeyah»,«rabbi-yonah»] at * <;> grind

end Talmud.LandNullificationReports

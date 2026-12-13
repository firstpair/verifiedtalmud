import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 4b:1. An explanation invokes honor to Moses while Rabbi Natan gives purification as the purpose.
MODEL: Test whether both explanations could be treated as exclusive purposes of the same episode. In each reading only the other proposed purpose is excluded. Distinguishing the call from the preparation removes that identification.
-/
namespace Talmud.MosesCloudExplanation
open Catalog

def test (v w : Person) (h p : Prop) := v=«moses» ∧ w=«rabbi-natan-habavli» ∧ ((h ∧ ¬p) ∨ (p ∧ ¬h))

theorem criterion (h p : Prop) :
    test «moses» «rabbi-natan-habavli» h p ∧ h ↔ h ∧ ¬p := by
  simp [test,«moses»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (h p : Prop) :
    test «moses» «rabbi-natan-habavli» h False ∧ test «moses» «rabbi-natan-habavli» False p ↔ h ∧ p ∧ ¬test «moses» «rabbi-natan-habavli» h p := by
  simp [test,«moses»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.MosesCloudExplanation

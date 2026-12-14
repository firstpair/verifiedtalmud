import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:1:6. Rabbi Immi recalls an allowance and the passage distinguishes exclusive animal fodder.
MODEL: Test the stated route to permission for keeping produce moist. Treat exclusive fodder as an obstacle overcome by buying grass for that purpose.
-/
namespace Talmud.FodderPurposeExclusion
open Catalog

def test (v : Person) (f p : Prop) := v=«rebbi-immi» ∧ (¬f ∨ p)

theorem criterion (f p : Prop) :
    test «rebbi-immi» f p ∧ ¬test «rebbi-immi» f False ↔ f ∧ p := by
  simp [test] at * <;> grind

theorem boundary (f p : Prop) :
    (test «rebbi-immi» f p ↔ test «rebbi-immi» (¬f) p) ↔ p := by
  simp [test] at * <;> grind

end Talmud.FodderPurposeExclusion

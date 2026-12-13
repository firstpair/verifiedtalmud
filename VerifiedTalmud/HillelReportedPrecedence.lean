import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 75a:6. Samuel endorses Hillel’s prohibition but the closing voice rejects that ruling.
MODEL: Distinguish reporting a restriction from independently adopting it. Test agreement only on this practice, assuming binary outcomes.
-/
namespace Talmud.HillelReportedPrecedence
open Catalog

def test (v w : Person) (h s c : Prop) := v=«shmuel-(amora)» ∧ w=«hillel» ∧ (h ∧ (s ↔ h) ∧ ¬(c ↔ s))

theorem criterion (h s c : Prop) (q : test «shmuel-(amora)» «hillel» h s c) :
    ¬c ∧ ¬(h ↔ c) := by
  simp [test,«shmuel-(amora)»,«hillel»] at * <;> grind

theorem boundary (h s : Prop) :
    test «shmuel-(amora)» «hillel» h s False ∨ test «shmuel-(amora)» «hillel» h s True ↔ h ∧ s := by
  simp [test,«shmuel-(amora)»,«hillel»] at * <;> grind

end Talmud.HillelReportedPrecedence

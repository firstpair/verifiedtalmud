import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 146b:7. Rav’s reported prohibition of oil by analogy to wax is challenged by a contrary report while Shmuel permits oil.
MODEL: Let r select the contrary report and o indicate oil instead of wax. Compare permission only under these reports, assuming the wax prohibition.
-/
namespace Talmud.OilWaxTransmission
open Catalog

def test (v : Person) (r o : Prop) := o ∧ (v=«shmuel-(amora)» ∨ (v=«rav» ∧ r))

theorem criterion (r o : Prop) :
    test «shmuel-(amora)» r o ∧ ¬test «rav» r o ↔ o ∧ ¬r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (o : Prop) :
    (test «rav» True o ∧ ¬test «rav» False o ↔ o) ∧ (test «shmuel-(amora)» True o ↔ test «shmuel-(amora)» False o) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.OilWaxTransmission

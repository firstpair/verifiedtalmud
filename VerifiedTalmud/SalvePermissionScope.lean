import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 108b:12. Mar Ukva reports Shmuel’s permission for prior preparation, challenged when extended to extra actions.
MODEL: Compare the broad application with the objection limiting it. This concerns Sabbath classification only.
-/
namespace Talmud.SalvePermissionScope
open Catalog

def test (v w : Person) (r p e : Prop) := v=«mar-ukva» ∧ w=«shmuel-(amora)» ∧ (p ∧ (r → ¬e))

theorem criterion (p e : Prop) :
    test «mar-ukva» «shmuel-(amora)» False p e ∧ ¬test «mar-ukva» «shmuel-(amora)» True p e ↔ p ∧ e := by
  simp [test,«mar-ukva»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r p : Prop) :
    test «mar-ukva» «shmuel-(amora)» r p False ∧ ¬test «mar-ukva» «shmuel-(amora)» r p True ↔ p ∧ r := by
  simp [test,«mar-ukva»,«shmuel-(amora)»] at * <;> grind

end Talmud.SalvePermissionScope

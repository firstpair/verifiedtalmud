import VerifiedTalmud.Catalog
/-! 84a:10. Jacob’s question and Rava’s response in the next paragraph. Interpret the analogy by subject matter. -/
namespace Talmud.CoveringAnalogy
open Catalog

def extensionRule (p : Person) (signs covering : Prop) :=
  (p = «yaakov-the-heretic» ∧ (signs → covering)) ∨ (p = «rava» ∧ ¬ covering)

theorem fork (s c : Prop) (h : s) : extensionRule «yaakov-the-heretic» s c ↔ ¬ extensionRule «rava» s c := by
  have n : «rava» ≠ «yaakov-the-heretic» := by decide
  simp [extensionRule,h,n,Ne.symm n]

theorem countermodel : extensionRule «rava» True False ∧ ¬ extensionRule «yaakov-the-heretic» True False := by
  have n : «rava» ≠ «yaakov-the-heretic» := by decide
  simp [extensionRule,n,Ne.symm n]

end Talmud.CoveringAnalogy

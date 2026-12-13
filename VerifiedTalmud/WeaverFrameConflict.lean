import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 47a:6. Rav and Shmuel as cited by Rav Yehuda impose an offering for reassembling the weaver’s frame, against an earlier permission.
MODEL: Restrict the joint teaching to the offering case and assume liability rules out permission. The scope of the permissive answer is a separate input.
-/
namespace Talmud.WeaverFrameConflict
open Catalog

def test (v w : Person) (a p : Prop) (l : Nat) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (l≤1 ∧ (a → l=1) ∧ (0<l → ¬p))

theorem criterion (a p : Prop) :
    (∃ l, test «rav» «shmuel-(amora)» a p l) ↔ ¬(a ∧ p) := by
  classical
  constructor <;> intro h
  · simp [test] at * <;> grind
  · refine ⟨if a then 1 else 0, ?_⟩
    simp [test] <;> grind

theorem boundary (a p : Prop) (l : Nat) (h : test «rav» «shmuel-(amora)» a p l) (q : ¬a) :
    test «rav» «shmuel-(amora)» a p (1-l) ↔ ¬p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.WeaverFrameConflict

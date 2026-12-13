import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 57a:7-10. The Gemara eliminates two possible settings of Rabbi Yohanan’s dilemma by checking both priestly status branches.
MODEL: For the marriage discussed let k mean retained sanctity and p and c the respective permissions under priestly lineage and congregation rules. A flag e records the resulting entitlement. Model the two sets of premises separately.
-/
namespace Talmud.TerumaStatusBranches
open Catalog

def test (v : Person) (k p c e : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ ¬p ∧ ¬c ∨ v=«rabbi-yose-b-chalafta» ∧ p ∧ c) ∧ (e ↔ k ∧ p ∨ ¬k ∧ c)

theorem criterion (k p c e : Prop) :
    (test «rabbi-yehudah-b-ilai» k p c e ∨ test «rabbi-yose-b-chalafta» k p c e) ↔ (p ↔ c) ∧ (e ↔ p) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (k p c d e : Prop) (h : test «rabbi-yehudah-b-ilai» k p c e ∨ test «rabbi-yose-b-chalafta» k p c e) (q : test «rabbi-yehudah-b-ilai» (¬k) p c d ∨ test «rabbi-yose-b-chalafta» (¬k) p c d) :
    e ↔ d := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.TerumaStatusBranches

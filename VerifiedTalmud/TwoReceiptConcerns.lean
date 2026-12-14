import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 16b:12-13. Rabbi Yehuda’s leniency regarding one decree need not extend to confusion with ordinary authentication.
MODEL: Track only the two proposed objections to accepting testimony. One concerns loss of a prior practice and one the danger of confusing authentication by a single witness. The first is set aside in the reply.
-/
namespace Talmud.TwoReceiptConcerns
open Catalog

def test (v : Person) (r c a : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬r ∧ (c → ¬a))

theorem criterion (r c a : Prop) (h : test «rabbi-yehudah-b-ilai» r c a) (q : a) :
    ¬r ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (r c a : Prop) (h : test «rabbi-yehudah-b-ilai» r c a) :
    test «rabbi-yehudah-b-ilai» r c (¬a) ↔ ¬c := by
  simp [test] at * <;> grind

end Talmud.TwoReceiptConcerns

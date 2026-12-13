import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 105a:6-7. Rabbi Ami answers Rabbi Abba bar Mamal’s suggestion to repeat an act already performed out of order.
MODEL: With later shoe removal fixed, track the risk of discounting the original act and drawing a further erroneous conclusion. These implications represent a possible public inference.
-/
namespace Talmud.PriorActAndRepetition
open Catalog

def test (v w : Person) (r d e : Prop) := v=«rabbi-ammi» ∧ w=«rebbi-abba-b-rebbi-mamal» ∧ ((r → d) ∧ (d → e))

theorem criterion (r d e : Prop) (h : test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» r d e) :
    (r → e) ∧ (¬e → ¬r) := by
  simp [test,«rabbi-ammi»,«rebbi-abba-b-rebbi-mamal»] at * <;> grind

theorem boundary (r d e : Prop) (h : test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» r d e) (k : ¬d) :
    ¬r ∧ test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» r d False ∧ test «rabbi-ammi» «rebbi-abba-b-rebbi-mamal» r d True := by
  simp [test,«rabbi-ammi»,«rebbi-abba-b-rebbi-mamal»] at * <;> grind

end Talmud.PriorActAndRepetition

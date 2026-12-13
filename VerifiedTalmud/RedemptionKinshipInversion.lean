import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:2:10. Rabbi Yose the Galilean and Rabbi Akiva reverse the effects of redemption by relatives and outsiders.
MODEL: The first flag denotes redemption by those specified, the second release rather than continued service.
-/
namespace Talmud.RedemptionKinshipInversion
open Catalog

def test (v : Person) (r f : Prop) := v=«rabbi-yose-hagelili» ∧ (r ↔ f) ∨ v=«rabbi-akiva» ∧ (r ↔ ¬f)

theorem criterion (r f : Prop) :
    test «rabbi-yose-hagelili» r f ↔ test «rabbi-akiva» (¬r) f := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

theorem boundary (r f : Prop) (_h : test «rabbi-yose-hagelili» r f ∨ test «rabbi-akiva» r f) :
    (test «rabbi-yose-hagelili» r f ↔ ¬test «rabbi-akiva» r f) ∧ (test «rabbi-yose-hagelili» r f ↔ test «rabbi-yose-hagelili» (¬r) (¬f)) := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.RedemptionKinshipInversion

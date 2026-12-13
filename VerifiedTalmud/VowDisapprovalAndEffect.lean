import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 22a:7-8. Shmuel criticizes a vow even if fulfilled and Rav Yosef adduces the contrast between formulas invoking the virtuous and the wicked.
MODEL: Compare the cited formula’s legal effect and the negative evaluation of an effective vow. Treat the two classifications independently of performance and leave other formulas aside.
-/
namespace Talmud.VowDisapprovalAndEffect
open Catalog

def test (v z : Person) (w e d : Prop) := v=«shmuel-(amora)» ∧ z=«rav-yosef-b-chiyya» ∧ ((w ↔ e) ∧ (e → d))

theorem criterion (w d : Prop) :
    (∃ e : Prop, test «shmuel-(amora)» «rav-yosef-b-chiyya» w e d) ↔ (w → d) := by
  constructor
  · rintro ⟨e,_,_,h,k⟩ q
    exact k (h.mp q)
  · exact fun q => ⟨w,rfl,rfl,Iff.rfl,q⟩

theorem boundary (w e : Prop) :
    (test «shmuel-(amora)» «rav-yosef-b-chiyya» w e True ∧ test «shmuel-(amora)» «rav-yosef-b-chiyya» w e False) ↔ ¬w ∧ ¬e := by
  simp [test,«shmuel-(amora)»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.VowDisapprovalAndEffect

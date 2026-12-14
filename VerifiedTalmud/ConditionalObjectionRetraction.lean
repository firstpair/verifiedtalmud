import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 33a:1-3. Rabbi Zeira may have argued on Rava’s assumptions without ever sharing them.
MODEL: Separate conditional acceptance of a distinction in an objection from personal endorsement. A retraction requires prior endorsement and subsequent rejection. Assume the earlier conditional objection was made.
-/
namespace Talmud.ConditionalObjectionRetraction
open Catalog

def test (v w : Person) (p r c : Prop) := v=«rav-zera» ∧ w=«rava» ∧ (c ∧ (r → p))

theorem criterion (p r c : Prop) (h : test «rav-zera» «rava» p r c) (q : ¬p) :
    ¬r ∧ test «rav-zera» «rava» True r c := by
  simp [test,«rav-zera»,«rava»] at * <;> grind

theorem boundary (p c : Prop) :
    test «rav-zera» «rava» p True c ∧ test «rav-zera» «rava» p False c ↔ p ∧ c := by
  simp [test,«rav-zera»,«rava»] at * <;> grind

end Talmud.ConditionalObjectionRetraction

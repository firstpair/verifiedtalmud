import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 43b:2-4. Rabbi Eliezer’s link from the leaven prohibition to the positive command is combined with the reading that extends the subject class.
MODEL: Model the person-directed expansion as sufficient for inclusion, without treating the proposed mixture reading as proof of exemption.
-/
namespace Talmud.MatzaInclusionRoute
open Catalog

def test (v : Person) (p l m : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((p → l) ∧ (l → m))

theorem criterion (p l m : Prop) (h : test «rabbi-eliezer-b-hyrcanus» p l m) (q : ¬m) :
    ¬l ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (p m : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p True m ∧ test «rabbi-eliezer-b-hyrcanus» p False m ↔ ¬p ∧ m := by
  simp [test] at * <;> grind

end Talmud.MatzaInclusionRoute

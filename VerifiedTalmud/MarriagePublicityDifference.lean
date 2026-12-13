import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:1:15. Rabbi Tanhum bar Hiyya contrasts publicity of marriage with that of betrothal.
MODEL: Test only concealment by denial under the proposed explanation. Assume public knowledge prevents concealment and use the stated mapping from marriage m to publicity p. The possibility of concealment is c.
-/
namespace Talmud.MarriagePublicityDifference
open Catalog

def test (v : Person) (m p c : Prop) := v=«rabbi-tanchum-b-chiya» ∧ ((m ↔ p) ∧ (p → ¬c))

theorem criterion (m p c : Prop) (q : test «rabbi-tanchum-b-chiya» m p c) (h : c) :
    ¬m ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (m p : Prop) :
    test «rabbi-tanchum-b-chiya» m p True ∧ test «rabbi-tanchum-b-chiya» m p False ↔ ¬m ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.MarriagePublicityDifference

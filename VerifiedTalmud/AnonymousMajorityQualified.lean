import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:11:8. Rabbi Zeira reads Reish Lakish’s attribution of anonymous Mishnah to Rabbi Meir as an observation about a majority.
MODEL: Compare counts m supporting the attribution and o others in a finite corpus. Only strict majority is modeled. This supplies neither an exhaustive attribution nor a rule for an individual text.
-/
namespace Talmud.AnonymousMajorityQualified
open Catalog

def test (v w : Person) (m o : Nat) := v=«rav-zera» ∧ w=«rabbi-shimon-b-lakish» ∧ (o<m)

theorem criterion (m o e : Nat) (q : test «rav-zera» «rabbi-shimon-b-lakish» m o) :
    test «rav-zera» «rabbi-shimon-b-lakish» m (o+e) ↔ e<m-o := by
  simp [test,«rav-zera»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (m o e : Nat) (q : e≤m) :
    test «rav-zera» «rabbi-shimon-b-lakish» (m-e) (o+e) ↔ o+2*e<m := by
  simp [test,«rav-zera»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.AnonymousMajorityQualified

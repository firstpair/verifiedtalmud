import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 58b:8-10. Ravin locates disagreement in divorce while recording two common rulings.
MODEL: Use disjoint case counts for declaration, disqualified brother, and divorce, with the other facts fixed as reported.
-/
namespace Talmud.TerumaThreeCases
open Catalog

def test (v : Person) (declaration disqualified divorced admitted : Nat) := admitted+disqualified=declaration+disqualified+(if v=«rabbi-yochanan-b-napacha» then divorced else 0)

theorem gap (a b c x y : Nat) (h : test «rabbi-yochanan-b-napacha» a b c x) (k : test «rabbi-shimon-b-lakish» a b c y) :
    x-y=c ∧ y≤x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem reconstruct (a b c x y : Nat) (h : test «rabbi-yochanan-b-napacha» a b c x) (k : test «rabbi-shimon-b-lakish» a b c y) :
    a+b+c-x=b ∧ a=y := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.TerumaThreeCases

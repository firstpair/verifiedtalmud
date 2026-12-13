import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 4b:8-9. The Gemara argues that Rabbi Akiva’s exemption at three would reward strategic overstatement if two required an oath.
MODEL: Assign an illustrative cost to taking an oath. Compare only the two admissions and exclude all other incentives.
-/
namespace Talmud.ExtraAdmission
open Catalog

def test (v : Person) (oathCost : Nat) (twoRequires : Prop) [Decidable twoRequires] := v=«rabbi-akiva» ∧ 3<2+(if twoRequires then oathCost else 0)

theorem incentive (k : Nat) :
    (test «rabbi-akiva» k True ∧ ¬test «rabbi-akiva» k False) ↔ 2≤k := by
  simp [test] at * <;> omega

theorem noStrategy (p : Prop) [Decidable p] :
    (∀ k, ¬test «rabbi-akiva» k p) ↔ ¬p := by
  constructor
  · intro h e; have a:=h 2; simp [test,e] at a
  · intro h k; simp [test,h]

end Talmud.ExtraAdmission

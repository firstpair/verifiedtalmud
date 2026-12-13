import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 26a:9. Rabbi Yohanan’s two-challenger minimum rejects a suggested distinction involving Rabban Shimon ben Gamliel.
MODEL: Compare one and two as proposed thresholds against the reported common minimum, not a final rule of priestly status.
-/
namespace Talmud.OneChallengerRefutation
open Catalog

def test (v w : Person) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabban-shimon-b-gamliel-(ii)» ∧ (2≤n)

theorem criterion (n : Nat) :
    1≤n ∧ ¬test «rabbi-yochanan-b-napacha» «rabban-shimon-b-gamliel-(ii)» n ↔ n=1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (a b : Nat) (h : ¬test «rabbi-yochanan-b-napacha» «rabban-shimon-b-gamliel-(ii)» a) (q : ¬test «rabbi-yochanan-b-napacha» «rabban-shimon-b-gamliel-(ii)» b) :
    test «rabbi-yochanan-b-napacha» «rabban-shimon-b-gamliel-(ii)» (a+b) ↔ a=1 ∧ b=1 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.OneChallengerRefutation

import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 45a:7. Rabban Shimon ben Gamliel assigns three undesignated animals by fitness.
MODEL: Assume exclusive fitness for the three roles in the case described. Let a, b and c count candidates of each type. A complete assignment requires a candidate for every role.
-/
namespace Talmud.UnspecifiedNaziriteTrio
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (a+b+c=3 ∧ 0<a ∧ 0<b ∧ 0<c)

theorem criterion (a b c : Nat) (h : a+b+c=3) :
    ¬test «rabban-shimon-b-gamliel-(ii)» a b c ↔ 2≤a ∨ 2≤b ∨ 2≤c := by
  simp [test] at * <;> omega

theorem boundary (a b c d e f : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» a b c) (h : test «rabban-shimon-b-gamliel-(ii)» d e f) :
    a=d ∧ b=e ∧ c=f ∧ a=1 ∧ b=1 ∧ c=1 := by
  simp [test] at * <;> omega

end Talmud.UnspecifiedNaziriteTrio

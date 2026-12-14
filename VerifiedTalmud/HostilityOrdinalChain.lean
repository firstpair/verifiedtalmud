import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49b:11. The passage intensifies a sequence of rhetorical comparisons.
MODEL: Encode the rankings of the four parties as a strict ordinal ranking in natural numbers without empirical claims about any group.
-/
namespace Talmud.HostilityOrdinalChain
open Catalog

def test (a b c d : Nat) := a<b ∧ b<c ∧ c<d

theorem criterion (a b c d : Nat) (h : test a b c d) :
    a+3≤d ∧ (d=a+3 → b=a+1 ∧ c=a+2) := by
  simp [test] at * <;> grind

theorem boundary (a d : Nat) :
    (∃ b c : Nat, test a b c d) ↔ a+3≤d := by
  constructor
  · rintro ⟨b,c,h⟩
    grind [test]
  · intro h
    exact ⟨a+1,a+2,by grind [test]⟩

end Talmud.HostilityOrdinalChain

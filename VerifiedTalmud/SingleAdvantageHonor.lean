import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 113b:15-16. The continuation of Rabbah bar bar Hana’s transmission requires respect for superiority even in a single matter.
MODEL: Attribute the sequence to its opening reporter only. Compare two people on two known matters using ordinal scores, requiring honor on either superiority. No converse about other grounds of honor is assumed.
-/
namespace Talmud.SingleAdvantageHonor
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbah-bar-bar-chanah» ∧ (a<c ∨ b<d)

theorem criterion (a b c d : Nat) :
    test «rabbah-bar-bar-chanah» a b c d ∧ test «rabbah-bar-bar-chanah» c d a b ↔ a<c ∧ d<b ∨ c<a ∧ b<d := by
  simp [test] at * <;> omega

theorem boundary (a b c d : Nat) :
    ¬test «rabbah-bar-bar-chanah» a b c d ∧ ¬test «rabbah-bar-bar-chanah» c d a b ↔ a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.SingleAdvantageHonor

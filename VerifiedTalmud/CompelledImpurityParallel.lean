import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:1:4. The discussion raises parallel objections about an impurity offering and disruption of the count.
MODEL: Test the suggested argument that both consequences presuppose continuing nazirite status. No final decision or identification of the earlier Rabbi Huna is assumed.
-/
namespace Talmud.CompelledImpurityParallel
open Catalog

def test (n o c : Prop) := (o → n) ∧ (c → n)

theorem criterion (o c : Prop) :
    test True o c ∧ ¬test False o c ↔ o ∨ c := by
  simp [test] at * <;> grind

theorem boundary (n o : Prop) :
    test n o True ∧ test n o False ↔ n := by
  simp [test] at * <;> grind

end Talmud.CompelledImpurityParallel

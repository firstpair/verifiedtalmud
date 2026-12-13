import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 68a:16-17. The discussion reconciles Rabbi’s tenth with the reported twelfth through availability of an estimate.
MODEL: Compare that specific estimated award with the default using whole units and exact fractions. Do not generalize the twelfth to every estimate.
-/
namespace Talmud.EstimatedDowryDifference
open Catalog

def test (v : Person) (estimated : Prop) (estate award : Nat) := v=«rabi» ∧ (estimated ∧ estate=12*award ∨ ¬estimated ∧ estate=10*award)

theorem criterion (e a b : Nat) (_h : test «rabi» False e a) (_k : test «rabi» True e b) :
    60*(a-b)=e := by
  simp [test] at * <;> grind

theorem boundary (e a b : Nat) (_h : test «rabi» False e a) (_k : test «rabi» True e b) :
    5*a=6*b ∧ (a=b ↔ e=0) := by
  simp [test] at * <;> grind

end Talmud.EstimatedDowryDifference

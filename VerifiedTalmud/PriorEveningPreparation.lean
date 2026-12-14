import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 88a:9. The baraita’s evening must precede the immersion if preparation is to help.
MODEL: Use ordered instants for consecutive evenings and a possible immersion strictly between them. Only temporal efficacy is tested.
-/
namespace Talmud.PriorEveningPreparation
open Catalog

def test (a b i p : Nat) := a<i ∧ i<b ∧ (p=a ∨ p=b) ∧ p<i

theorem criterion (a b i p : Nat) (h : test a b i p) :
    b-i<b-p ∧ p=a := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    (∀ j, a<j → j<b → test a b j a) ∧ ¬∃ j, test a b j b := by
  simp [test] at * <;> grind

end Talmud.PriorEveningPreparation

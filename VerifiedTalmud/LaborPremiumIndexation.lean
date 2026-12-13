import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 77a:8-9. The employer disputes carrying an original one-dinar premium over to an increased market rate.
MODEL: Compare a fixed offer with a floating premium when the market rises to the offer. Use integral dinars.
-/
namespace Talmud.LaborPremiumIndexation
open Catalog

def test (f : Prop) (a b x : Nat) := b=a+1 ∧ (f ∧ x=b+1 ∨ ¬f ∧ x=a+1)

theorem criterion (a b x y : Nat) (q : test False a b x) (h : test True a b y) :
    x=b ∧ y-x=b-a := by
  simp [test] at * <;> grind

theorem boundary (a b x : Nat) (h : b=a+1) :
    (test False a b x ∨ test True a b x) ↔ b≤x ∧ x≤a+2 := by
  simp [test] at * <;> grind

end Talmud.LaborPremiumIndexation

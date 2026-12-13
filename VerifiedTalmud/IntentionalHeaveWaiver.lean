import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:1. The principal alone is owed for deliberate consumption of heave and the priest may waive it.
MODEL: Use a complete waiver or none, no surcharge. Compare independent claims with one aggregated claim.
-/
namespace Talmud.IntentionalHeaveWaiver
open Catalog

def test (w : Prop) (p x : Nat) := (w ∧ x=0) ∨ (¬w ∧ x=p)

theorem criterion (w : Prop) (a b x y : Nat) (q : test w a x) (h : test w b y) :
    test w (a+b) (x+y) ∧ x+y≤a+b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (q : 0<a) (h : 0<b) (w : Prop) :
    ¬test w (a+b) a := by
  simp [test] at * <;> grind

end Talmud.IntentionalHeaveWaiver

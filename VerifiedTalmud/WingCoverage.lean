import VerifiedTalmud.Catalog

namespace Talmud.WingCoverage
open Catalog

/- SOURCE: Chullin 65a:7.
MODELING: Represent the two majority measurements separately in common units, using strict majorities. Pappa requires both versions at once. -/

def both (p : Person) (along : Nat) (around : Nat) (length : Nat) (girth : Nat) := p=«rav-pappa» ∧ 2*along>length ∧ 2*around>girth

def combined (along : Nat) (around : Nat) (length : Nat) (girth : Nat) := 2*(along+around)>length+girth

theorem pooledMajority (along : Nat) (around : Nat) (length : Nat) (girth : Nat) : (both «rav-pappa» along around length girth → combined along around length girth) ∧ combined 2 4 4 4 ∧ ¬both «rav-pappa» 2 4 4 4 := by
  unfold both combined at *
  grind

theorem marginalGain (along : Nat) (around : Nat) (length : Nat) (girth : Nat) : ¬both «rav-pappa» along around length girth ∧ both «rav-pappa» (along+1) around length girth ↔ 2*around>girth ∧ (length=2*along ∨ length=2*along+1) := by
  unfold both at *
  grind

end Talmud.WingCoverage

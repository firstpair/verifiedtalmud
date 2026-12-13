import VerifiedTalmud.Catalog

namespace Talmud.ThreeReadersReading
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:1:7.
MODELING: Count opening and closing blessings under Zeira’s two alternatives, with one of each for every independent reader. -/

def model (p : Person) (beforeCount : Nat) (afterCount : Nat) (middle : Nat) (joint : Prop) := p=«rav-zera» ∧ ((joint ∧ beforeCount=1 ∧ afterCount=1 ∧ middle=0) ∨ (¬joint ∧ beforeCount=3 ∧ afterCount=3 ∧ middle=2))

theorem observableTotal (beforeCount : Nat) (afterCount : Nat) (middle : Nat) (joint : Prop) : model «rav-zera» beforeCount afterCount middle joint → beforeCount+afterCount=2*middle+2 := by
  unfold model at *
  grind

theorem identifyingTreatment (beforeCount : Nat) (afterCount : Nat) (middle : Nat) (joint : Prop) : model «rav-zera» beforeCount afterCount middle joint → (2<beforeCount+afterCount ↔ ¬joint) := by
  unfold model at *
  grind

end Talmud.ThreeReadersReading

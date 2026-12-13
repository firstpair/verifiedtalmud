import VerifiedTalmud.Catalog

namespace Talmud.JoshuaRemnant
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:18.
MODELING: Read Yohanan’s exception inclusively with Joshua a member of the reported eighty thousand. This is internal narrative arithmetic. -/

def account (p : Person) (survivors : Nat) (lost : Nat) := p=«rabbi-yochanan-b-napacha» ∧ survivors+lost=80000

def exceptional (p : Person) (survivors : Nat) := p=«joshua-b-yehosadaq» ∧ survivors=1

theorem residualCount (survivors : Nat) (lost : Nat) : account «rabbi-yochanan-b-napacha» survivors lost → exceptional «joshua-b-yehosadaq» survivors → lost=79999 := by
  unfold account exceptional at *
  grind

theorem noExtraException (survivors : Nat) (lost : Nat) : account «rabbi-yochanan-b-napacha» survivors lost → 79999≤lost → (exceptional «joshua-b-yehosadaq» survivors ↔ survivors≠0) := by
  unfold account exceptional at *
  grind

end Talmud.JoshuaRemnant

import VerifiedTalmud.Catalog

namespace Talmud.TwoHandedRebuke
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:2:26.
MODELING: Compare Yohanan's paired maxim and the counterexample attributed to Elisha. Assume rejection and welcome by the same hand are incompatible, not that they exhaust the possibilities. -/

def teaching (p : Person) (leftReject : Prop) (rightWelcome : Prop) := p=«rabbi-yochanan-b-napacha» ∧ leftReject ∧ rightWelcome

def exampleCase (p : Person) (leftReject : Prop) (rightReject : Prop) := p=«elisha» ∧ leftReject ∧ rightReject

theorem conflictConcernsTheRight (leftReject : Prop) (rightWelcome : Prop) (rightReject : Prop) : ¬(rightWelcome ∧ rightReject) → exampleCase «elisha» leftReject rightReject → leftReject ∧ ¬teaching «rabbi-yochanan-b-napacha» leftReject rightWelcome := by
  unfold teaching exampleCase at *
  grind

theorem lessThanCompliance (leftReject : Prop) : leftReject → ¬exampleCase «elisha» leftReject False ∧ ¬teaching «rabbi-yochanan-b-napacha» leftReject False ∧ teaching «rabbi-yochanan-b-napacha» leftReject True := by
  unfold teaching exampleCase at *
  grind

end Talmud.TwoHandedRebuke

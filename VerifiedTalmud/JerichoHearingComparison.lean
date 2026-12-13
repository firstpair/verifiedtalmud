import VerifiedTalmud.Catalog

namespace Talmud.JerichoHearingComparison
open Catalog

/- SOURCE: Yoma 20b:7–9.
MODELING: Compare Gevini's three parasangs with the ten parasangs Rabbi Yohanan reports for Jerusalem to Jericho. Use arbitrary positive units per parasang. A common possible distance error bound is a sensitivity test. Neither report states a maximum audible range. -/

def crierReport (p : Person) (scale : Nat) (crier : Nat) := p=«gevini-the-crier» ∧ crier=3*scale

def spanReport (p : Person) (scale : Nat) (priest : Nat) := p=«rabbi-yochanan-b-napacha» ∧ priest=10*scale

theorem multiplicativeComparison (scale : Nat) (crier : Nat) (priest : Nat) : crierReport «gevini-the-crier» scale crier → spanReport «rabbi-yochanan-b-napacha» scale priest → 0<scale → 3*crier<priest ∧ priest<4*crier := by
  unfold crierReport spanReport at *
  grind

theorem separationUnderUncertainty (scale : Nat) (crier : Nat) (priest : Nat) (errorMargin : Nat) : crierReport «gevini-the-crier» scale crier → spanReport «rabbi-yochanan-b-napacha» scale priest → (crier+errorMargin<priest-errorMargin ↔ 2*errorMargin<7*scale) := by
  unfold crierReport spanReport at *
  grind

end Talmud.JerichoHearingComparison

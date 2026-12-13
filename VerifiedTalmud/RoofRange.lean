import VerifiedTalmud.Catalog

namespace Talmud.RoofRange
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 9:1:3.
MODELING: Compare the opening roof limits of Rav and Shmuel in whole cubits within one roof. Set aside subsequent qualifications about access. -/

def limited (p : Person) (width : Nat) (distance : Nat) := p=rav ∧ distance≤width ∧ distance≤4

def whole (p : Person) (width : Nat) (distance : Nat) := p=«shmuel-(amora)» ∧ distance≤width

theorem beyondFour (width : Nat) (distance : Nat) : whole «shmuel-(amora)» width distance ∧ ¬limited rav width distance ↔ 4<distance ∧ distance≤width := by
  unfold limited whole at *
  grind

theorem existenceOfADifference (width : Nat) : (∃ d : Nat, whole «shmuel-(amora)» width d ∧ ¬limited rav width d) ↔ 4<width := by
  unfold whole limited
  constructor
  · rintro ⟨d,h,g⟩
    grind
  · intro h
    exact ⟨5,by grind⟩

end Talmud.RoofRange

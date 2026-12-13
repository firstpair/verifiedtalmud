import VerifiedTalmud.Catalog
/-! 1:6:3. SOURCE moving a fallen object to protect Jeremiah was explained by danger. MODELING the rescue ground independently of Hoshaia’s disputed ordinary rationale. -/
namespace Talmud.DangerPrecedent
open Catalog

def sufficient (patient : Person) (danger general : Prop) :=
  (patient = «rabbi-yirmeyah» ∧ danger) ∨ general

theorem underdetermined (d : Prop) :
    sufficient «rabbi-yirmeyah» d True ∧ sufficient «rabbi-yirmeyah» d False ↔ d := by simp [sufficient]

theorem ordinary (d g : Prop) (h : ¬ d) : sufficient «rabbi-yirmeyah» d g ↔ g := by simp [sufficient,h]

theorem inference (d g : Prop) (a : sufficient «rabbi-yirmeyah» d g) (h : ¬ g) : d := by
  simp [sufficient,h] at a
  exact a

end Talmud.DangerPrecedent

import VerifiedTalmud.Catalog

namespace Talmud.StudentsDilemma
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:1:7.
MODELING: Reconstruct Rabbi Mana's two challenges to the students. Treat each food as excluded in mourning and the defilement as requiring mourner status. Test whether any assignment of status can reconcile the behavior. -/

def requirements (mourner : Prop) (defiled : Prop) (meat : Prop) (wine : Prop) := (mourner → ¬meat ∧ ¬wine) ∧ (¬mourner → ¬defiled)

theorem noConsistentStatus (defiled : Prop) (meat : Prop) (wine : Prop) : (∃ m : Prop, requirements m defiled meat wine) ↔ ¬defiled ∨ (¬meat ∧ ¬wine) := by
  unfold requirements
  constructor
  · grind
  · intro h
    exact ⟨defiled,by grind⟩

theorem differentRepairs (mourner : Prop) (defiled : Prop) (meat : Prop) (wine : Prop) : defiled → (requirements mourner defiled meat wine ↔ mourner ∧ ¬meat ∧ ¬wine) := by
  unfold requirements at *
  grind

end Talmud.StudentsDilemma

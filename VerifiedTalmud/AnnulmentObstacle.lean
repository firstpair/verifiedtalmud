import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 5a:8-10. The objection invokes possible dissolution of a nazirite undertaking against two proposed analogies.
MODEL: Compare proof routes for a plain negative command and a combined command. Both face the same objection, other premises independent.
-/
namespace Talmud.AnnulmentObstacle
open Catalog

def route (annullable otherwise : Prop) := otherwise ∧ ¬annullable

theorem criterion (a b c : Prop) :
    (route a b ∨ route a c) ↔ ¬a ∧ (b ∨ c) := by
  simp [route] at * <;> grind

theorem boundary (a b c : Prop) (h : b ∨ c) :
    (¬route a b ∧ ¬route a c) ↔ a := by
  simp [route] at * <;> grind

end Talmud.AnnulmentObstacle

import VerifiedTalmud.Catalog

namespace Talmud.StoppingWalk
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:1:6.
MODELING: Standing interpreted as stopping a walk. Model the minimum change among three postures, with a walking person stopping on foot. The text denies an obligation to rise, without barring a voluntary rise. -/

inductive Pose where | seated | still | walking
def stop : Pose → Pose
  | .walking => .still
  | x => x
def teaching (via source : Person) (f : Pose → Pose) :=
  via = «rebbi-uri» ∧ source = «shmuel-(amora)» ∧
  f .walking = .still ∧ f .seated = .seated ∧ f .still = .still

theorem minimal {f} (h : teaching «rebbi-uri» «shmuel-(amora)» f) :
    f = stop := by
  obtain ⟨_,_,a,b,c⟩ := h
  funext x
  cases x <;> simp [stop,a,b,c]

theorem change {f} (h : teaching «rebbi-uri» «shmuel-(amora)» f) (x : Pose) :
    (f x ≠ x ↔ x = .walking) ∧ f (f x) = f x := by
  rw [minimal h]
  cases x <;> simp [stop]

theorem rising {f} (h : teaching «rebbi-uri» «shmuel-(amora)» f) :
    ¬ ∀ x, f x = .still := by
  rw [minimal h]
  intro e
  cases e .seated

end Talmud.StoppingWalk

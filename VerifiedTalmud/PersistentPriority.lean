import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:12:1-2. The hearing wife’s subsequent union makes the first disability persist even after her death.
MODEL: In the case of the deaf wife first, test loss of the temporary bar on the two histories distinguished by the Gemara.
-/
namespace Talmud.PersistentPriority
open Catalog

def blocked (alive subsequent : Prop) := alive ∨ subsequent

theorem criterion (a s : Prop) :
    blocked a s ∧ ¬blocked False s ↔ a ∧ ¬s := by
  simp [blocked] at * <;> grind

theorem boundary (a s : Prop) :
    (blocked a s ↔ blocked a (¬s)) ↔ a := by
  simp [blocked] at * <;> grind

end Talmud.PersistentPriority

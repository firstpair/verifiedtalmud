import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 4:1:1. The Mishnah distinguishes precautionary impurity from two consequences withheld on grounds of doubt.
MODEL: Nonempty possible histories. Compare some positive evidence with certainty. This formalizes the distinction in this case only.
-/
namespace Talmud.DoubtConsequences
open Catalog

def precaution (p : Nat → Prop) := ∃ i, p i
def certain (p : Nat → Prop) := ∀ i, p i

theorem split (p : Nat → Prop) :
    (precaution p ∧ ¬certain p) ↔ ∃ i j, p i ∧ ¬p j := by
  simp [precaution, certain] <;> grind

theorem cannotRecover (f : Prop → Prop) :
    ¬∀ p, certain p ↔ f (precaution p) := by
  intro h
  have a := h (fun _ => True)
  have b := h (fun i => i=0)
  have no : ¬certain (fun i => i=0) := fun t => by have := t 1; omega
  exact no (b.mpr (by simpa [precaution] using a.mp (fun _ => trivial)))

end Talmud.DoubtConsequences

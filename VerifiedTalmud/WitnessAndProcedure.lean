import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:8:4. Rav denies effect with one witness. Samuel distinguishes absence of preliminary arrangements from lack of legal effect.
MODEL: Compare two tests under the hypothesis that both apply. Hold other conditions fixed.
-/
namespace Talmud.WitnessAndProcedure
open Catalog

def effect (v : Person) (single works : Prop) :=
  v=«rav» ∧ (single → ¬works)

def irregular (v : Person) (arranged works : Prop) :=
  v=«shmuel-(amora)» ∧ (¬arranged → works)

theorem consistency (s a : Prop) :
    (∃ w, effect «rav» s w ∧ irregular «shmuel-(amora)» a w) ↔ (s → a) := by
  constructor
  · rintro ⟨w,⟨_,h⟩,⟨_,k⟩⟩; grind
  · intro h; exact ⟨¬a,⟨rfl,fun x y => y (h x)⟩,⟨rfl,id⟩⟩

theorem forced (s a w : Prop) (h : effect «rav» s w) (k : irregular «shmuel-(amora)» a w)
    (caseGiven : s ∨ ¬a) : w ↔ ¬s := by
  simp [effect,irregular] at *; grind

end Talmud.WitnessAndProcedure

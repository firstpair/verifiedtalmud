import VerifiedTalmud.Catalog

namespace Talmud.VowKnowledge
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:7:1.
MODELING: In the first case the Hebrew explicitly permits annulment. The English leaves that verb out. Compare ignorance of the power with failure to recognize this vow where the power is known. Other cases are outside the model. -/

def relevant (power thisVow : Prop) := ¬power ∨ ¬thisVow
def permits (p : Person) (power thisVow : Prop) :=
  p = «rabbi-meir» ∧ relevant power thisVow ∧ ¬power
def sages (power thisVow : Prop) := ¬power ∨ (power ∧ ¬thisVow)

theorem dispute (p v : Prop) :
    (sages p v ∧ ¬permits «rabbi-meir» p v) ↔ p ∧ ¬v := by
  unfold sages permits relevant
  grind

theorem coarse :
    ¬∃ f : Prop → Prop, ∀ p v, relevant p v → (f (relevant p v) ↔ permits «rabbi-meir» p v) := by
  rintro ⟨f,h⟩
  have a := h False True (by simp [relevant])
  have b := h True False (by simp [relevant])
  simp [permits,relevant] at a b
  contradiction

end Talmud.VowKnowledge

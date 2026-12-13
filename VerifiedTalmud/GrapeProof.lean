import VerifiedTalmud.Catalog

namespace Talmud.GrapeProof
open Catalog

/- SOURCE: Chullin 36b:6–8.
MODELING: Use Hillel’s initial answer and Shammai’s affirmative answer, without making silence a separate ruling. Abaye separates a rabbinic basis for suspension from a Torah basis needed to resolve the stronger question. -/

def susceptible (p : Person) (rabbinic torah : Prop) :=
  torah ∨ (p=Person.shammai ∧ rabbinic)
def resolves (p : Person) (torah : Prop) := p=abaye ∧ torah

theorem contrast (r t : Prop) :
    (susceptible Person.shammai r t ∧ ¬susceptible Person.hillel r t) ↔ r ∧ ¬t := by
  have ne : Person.hillel ≠ Person.shammai := by decide
  unfold susceptible
  grind

theorem gap (r t : Prop) :
    (susceptible Person.shammai r t ∧ ¬resolves abaye t) ↔
    susceptible Person.shammai r t ∧ ¬susceptible Person.hillel r t := by
  rw [contrast]
  unfold susceptible resolves
  grind

theorem weakerEvidence :
    ¬∃ f : Prop → Prop, ∀ r t, f (susceptible Person.shammai r t) ↔ resolves abaye t := by
  rintro ⟨f,h⟩
  have x := h True False
  have y := h False True
  simp [susceptible,resolves] at x y
  contradiction

end Talmud.GrapeProof

import VerifiedTalmud.Catalog

namespace Talmud.CrossOrgan
open Catalog

/- SOURCE: Chullin 55b:3–4.
MODELING: Ashi rejects transferring classifications between organs. Use the cited opposite counterexamples as two abstract pairs of verdicts, without medical application. -/

def crossOrgan (p : Person) (lung : Prop) (kidney : Prop) := p=«rav-ashi» ∧ (¬(lung → kidney) ∨ ¬(kidney → lung))

theorem criterion (lung : Prop) (kidney : Prop) : crossOrgan «rav-ashi» lung kidney ↔ ¬(lung ↔ kidney) := by
  unfold crossOrgan at *
  grind

theorem consequence : crossOrgan «rav-ashi» True False ∧ crossOrgan «rav-ashi» False True ∧ ¬crossOrgan «rav-ashi» True True := by
  unfold crossOrgan at *
  grind

end Talmud.CrossOrgan

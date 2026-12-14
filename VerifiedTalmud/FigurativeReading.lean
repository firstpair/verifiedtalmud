import VerifiedTalmud.Catalog

namespace Talmud.FigurativeReading
open Catalog

/- SOURCE: Pesachim 49b:10.
MODELING: Treat Hiyya’s comparison as figurative only. Presence means the audience indicated in the teaching. Do not infer any literal act. -/

def teaching (p : Person) (present : Prop) (study : Prop) (compared : Prop) := p=«rabbi-chiyya» ∧ (present ∧ study → compared)

def overreach (compared : Prop) (literal : Prop) := compared → literal

theorem conflation (present : Prop) (study : Prop) (compared : Prop) (literal : Prop) : teaching «rabbi-chiyya» present study compared → present → study → ¬literal → compared ∧ ¬overreach compared literal := by
  unfold teaching overreach at *
  grind

theorem partialConditions  : teaching «rabbi-chiyya» True False False ∧ teaching «rabbi-chiyya» False True False ∧ ¬teaching «rabbi-chiyya» True True False := by
  unfold teaching at *
  grind

end Talmud.FigurativeReading

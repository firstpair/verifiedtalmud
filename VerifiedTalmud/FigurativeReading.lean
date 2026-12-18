import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FigurativeReading
open Catalog

/- SOURCE: Pesachim 49b:10.
MODELING: Treat Hiyya’s comparison as figurative only. Presence means the audience indicated in the teaching. Do not infer any literal act. -/

def teaching (p : Person) (present : Prop) (study : Prop) (compared : Prop) := p=«rabbi-chiyya» ∧ (present ∧ study → compared)

def overreach (compared : Prop) (literal : Prop) := compared → literal

def attribution10 : List String := ["תנא", "רבי", "חייא", "כל", "העוסק", "בתורה", "לפני", "עם", "הארץ", "כאילו", "בועל", "ארוסתו", "בפניו", "שנאמר", "(דברים", "לג,", "ד)", "תורה", "צוה", "לנו", "משה", "מורשה", "אל", "תקרי", "מורשה", "אלא", "מאורסה"]

def participant (p : Person) : Bool :=
  if p = «moses» then decide ((attribution10.drop 20).take 1 = ["משה"]) else
  false

theorem conflation (present : Prop) (study : Prop) (compared : Prop) (literal : Prop) : (participant «moses» = true) ∧
    (teaching «rabbi-chiyya» present study compared → present → study → ¬literal → compared ∧ ¬overreach compared literal) := by
  refine ⟨by decide, ?_⟩
  unfold teaching overreach at *
  grind

theorem partialConditions  : (participant «moses» = true) ∧
    (teaching «rabbi-chiyya» True False False ∧ teaching «rabbi-chiyya» False True False ∧ ¬teaching «rabbi-chiyya» True True False) := by
  refine ⟨by decide, ?_⟩
  unfold teaching at *
  grind

end Talmud.FigurativeReading

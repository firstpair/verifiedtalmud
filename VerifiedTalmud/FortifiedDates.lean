import VerifiedTalmud.Catalog

namespace Talmud.FortifiedDates
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:1:8.
MODELING: Use the reported effect of a fourteenth reading and test the concern about suppressing the fortified-city date. ReadAgain means a subsequent reading is allowed. -/

def earlier (p : Person) (readEarly : Prop) (fulfilled : Prop) := p=«rabbi-chiyya» ∧ (readEarly → fulfilled)

def erase (fulfilled : Prop) (readAgain : Prop) := fulfilled → ¬readAgain

theorem tension (readEarly : Prop) (fulfilled : Prop) (readAgain : Prop) : earlier «rabbi-chiyya» readEarly fulfilled → readEarly → readAgain → ¬erase fulfilled readAgain := by
  unfold earlier erase at *
  grind

theorem costOfElimination (readEarly : Prop) (fulfilled : Prop) (readAgain : Prop) : earlier «rabbi-chiyya» readEarly fulfilled → erase fulfilled readAgain → readAgain → ¬fulfilled ∧ ¬readEarly := by
  unfold earlier erase at *
  grind

end Talmud.FortifiedDates

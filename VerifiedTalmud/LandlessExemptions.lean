import VerifiedTalmud.Catalog

namespace Talmud.LandlessExemptions
open Catalog

/- SOURCE: Jerusalem Talmud Peah 3:7:4.
MODELING: Combine the reports in Rabbi Yohanan's name on appearance and declaration. Land is a necessary condition without a presumption that land alone obligates. -/

def rules (p : Person) (land : Prop) (appearance : Prop) (declaration : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬land → ¬appearance) ∧ (¬land → ¬declaration)

theorem positiveEvidence (land : Prop) (appearance : Prop) (declaration : Prop) : rules «rabbi-yochanan-b-napacha» land appearance declaration → appearance ∨ declaration → land := by
  unfold rules at *
  grind

theorem nonconverse (land : Prop) : land → rules «rabbi-yochanan-b-napacha» land True False ∧ rules «rabbi-yochanan-b-napacha» land False True := by
  unfold rules at *
  grind

end Talmud.LandlessExemptions

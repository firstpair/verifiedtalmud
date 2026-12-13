import VerifiedTalmud.Catalog

namespace Talmud.DateSubstitution
open Catalog

/- SOURCE: Pesachim 32a:4–5.
MODELING: Joseph gives one zuz per measure of figs and four per measure of dates. Abaye allows a marketability benefit even at equal value. Scale both prices linearly and ignore other fees. -/

def dateSubstitution (p : Person) (figs : Nat) (dates : Nat) := p=«rav-yosef-b-chiyya» ∧ (figs=4*dates)

theorem criterion (figs : Nat) (dates : Nat) (h : dateSubstitution «rav-yosef-b-chiyya» figs dates) : figs-dates=3*dates := by
  unfold dateSubstitution at *
  grind

theorem consequence (figs : Nat) : dateSubstitution «rav-yosef-b-chiyya» figs figs ↔ figs=0 := by
  unfold dateSubstitution at *
  grind

end Talmud.DateSubstitution

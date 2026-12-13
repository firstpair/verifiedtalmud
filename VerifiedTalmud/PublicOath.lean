import VerifiedTalmud.Catalog

namespace Talmud.PublicOath
open Catalog

/- SOURCE: Bava Metzia 58a:2–4.
MODELING: Rabba distinguishes those entitled to receive the oath from the treasurers who hear it. The exceptional loss case is assumed. -/

def publicOath (p : Person) (town : Prop) (present : Prop) := p=«rabbah-b-nachmani» ∧ (town ∧ present)

theorem criterion (town : Prop) (present : Prop) (h : present) : ¬publicOath «rabbah-b-nachmani» town present ↔ ¬town := by
  unfold publicOath at *
  grind

theorem consequence (town : Prop) (present : Prop) : publicOath «rabbah-b-nachmani» town True ∧ ¬publicOath «rabbah-b-nachmani» town present ↔ town ∧ ¬present := by
  unfold publicOath at *
  grind

end Talmud.PublicOath

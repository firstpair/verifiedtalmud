import VerifiedTalmud.Catalog

namespace Talmud.CoalPanEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:7:12–13.
MODELING: Test the argument against a compression requirement from the transported pan. Rabbi Abbahu supplies an alternative permitted content. A report of movement challenges necessity only if no other ground explains it. -/

def simple (moved : Prop) (compressed : Prop) := moved → compressed

def qualified (p : Person) (moved : Prop) (compressed : Prop) (fragrance : Prop) := p=«rabbi-abahu» ∧ (moved → compressed ∨ fragrance)

theorem reliefFromObjection (moved : Prop) (compressed : Prop) (fragrance : Prop) : qualified «rabbi-abahu» moved compressed fragrance ∧ ¬simple moved compressed ↔ moved ∧ ¬compressed ∧ fragrance := by
  unfold simple qualified at *
  grind

theorem limitOfPrecedent (moved : Prop) (compressed : Prop) (fragrance : Prop) : ¬compressed → ¬fragrance → (¬simple moved compressed ∧ ¬qualified «rabbi-abahu» moved compressed fragrance ↔ moved) := by
  unfold simple qualified at *
  grind

end Talmud.CoalPanEvidence

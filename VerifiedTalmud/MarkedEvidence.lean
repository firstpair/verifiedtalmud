import VerifiedTalmud.Catalog

namespace Talmud.MarkedEvidence
open Catalog

/- SOURCE: Moed Katan 5b:16–18.
MODELING: In the marked field question test reliance on tree evidence under Judah’s qualification. The two named classes can each supply competent testimony. -/

def markedEvidence (p : Person) (trees : Prop) (elder : Prop) (pupil : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (trees ∧ (elder ∨ pupil))

theorem criterion (trees : Prop) (elder : Prop) (pupil : Prop) : trees ∧ ¬markedEvidence «rabbi-yehudah-b-ilai» trees elder pupil ↔ trees ∧ ¬elder ∧ ¬pupil := by
  unfold markedEvidence at *
  grind

theorem consequence (trees : Prop) (elder : Prop) (pupil : Prop) : markedEvidence «rabbi-yehudah-b-ilai» trees elder pupil ∧ ¬markedEvidence «rabbi-yehudah-b-ilai» trees False pupil ↔ trees ∧ elder ∧ ¬pupil := by
  unfold markedEvidence at *
  grind

end Talmud.MarkedEvidence

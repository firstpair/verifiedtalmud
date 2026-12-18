import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MarkedEvidence
open Catalog

/- SOURCE: Moed Katan 5b:16–18.
MODELING: In the marked field question test reliance on tree evidence under Judah’s qualification. The two named classes can each supply competent testimony. -/

def markedEvidence (p : Person) (trees : Prop) (elder : Prop) (pupil : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (trees ∧ (elder ∨ pupil))

def attribution18 : List String := ["אמר", "רב", "פפא", "כי", "תניא", "ההיא", "בשדה", "שאבד", "בה", "קבר", "דציינוה", "יש", "בה", "אילנות", "בידוע", "שנחרש", "בה", "קבר", "אין", "בה", "אילנות", "בידוע", "שאבד", "בה", "קבר"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution18.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem criterion (trees : Prop) (elder : Prop) (pupil : Prop) : (participant «rav-pappa» = true) ∧
    (trees ∧ ¬markedEvidence «rabbi-yehudah-b-ilai» trees elder pupil ↔ trees ∧ ¬elder ∧ ¬pupil) := by
  refine ⟨by decide, ?_⟩
  unfold markedEvidence at *
  grind

theorem consequence (trees : Prop) (elder : Prop) (pupil : Prop) : (participant «rav-pappa» = true) ∧
    (markedEvidence «rabbi-yehudah-b-ilai» trees elder pupil ∧ ¬markedEvidence «rabbi-yehudah-b-ilai» trees False pupil ↔ trees ∧ elder ∧ ¬pupil) := by
  refine ⟨by decide, ?_⟩
  unfold markedEvidence at *
  grind

end Talmud.MarkedEvidence

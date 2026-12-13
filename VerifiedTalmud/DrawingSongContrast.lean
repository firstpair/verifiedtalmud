import VerifiedTalmud.Catalog

namespace Talmud.DrawingSongContrast
open Catalog

/- SOURCE: Sukkah 51a:8–11.
MODELING: Test the Mishnah's contrast with the view permitting even the water-drawing song and the proposed parallel prohibition. Consider Sabbath alone. -/

def mishna (drawing : Prop) (offering : Prop) := ¬drawing ∧ offering

def yose (p : Person) (drawing : Prop) := p=«rabbi-yose-b-yehudah» ∧ drawing

def parallel (p : Person) (drawing : Prop) (offering : Prop) := p=«rav-yosef-b-chiyya» ∧ (drawing ↔ offering)

theorem bothAlternativesExcluded (drawing : Prop) (offering : Prop) : mishna drawing offering → ¬yose «rabbi-yose-b-yehudah» drawing ∧ ¬parallel «rav-yosef-b-chiyya» drawing offering := by
  unfold mishna yose parallel at *
  grind

theorem recoveringTheContrast (drawing : Prop) (offering : Prop) : ¬yose «rabbi-yose-b-yehudah» drawing → ¬parallel «rav-yosef-b-chiyya» drawing offering → mishna drawing offering := by
  unfold mishna yose parallel at *
  grind

end Talmud.DrawingSongContrast

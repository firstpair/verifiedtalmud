import VerifiedTalmud.Catalog

namespace Talmud.GarrisonGifts
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:5:8.
MODELING: In Yose ben Simai's story reckon a sela as four dinars and count the commander's fifty separately. No obligation is inferred from the gifts. -/

def gifts (p : Person) (recipients : Nat) (total : Nat) := p=«yose-b-simai» ∧ total=4*recipients+50

theorem comparisonWithCommander (recipients : Nat) (total : Nat) : gifts «yose-b-simai» recipients total → (50<total-50 ↔ 13≤recipients) := by
  unfold gifts at *
  grind

theorem inexactEquality (recipients : Nat) (total : Nat) : gifts «yose-b-simai» recipients total → total≠100 := by
  unfold gifts at *
  grind

end Talmud.GarrisonGifts

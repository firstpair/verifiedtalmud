import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ComparisonDefeater
open Catalog

/- SOURCE: Menachot 6a:5–7.
MODELING: Ashi identifies a disanalogy based on matching restrictions for participants. The reply introduces another case lacking that feature. Test the reach of this objection, not the entire derivation. -/

def comparisonDefeater (p : Person) (initial : Prop) (alternate : Prop) (matched : Prop) := p=«rav-ashi» ∧ (initial ∧ (alternate → matched))

def attribution7 : List String := ["אמר", "ליה", "רב", "אחא", "סבא", "לרב", "אשי", "יוצא", "דופן", "יוכיח", "שלא", "עשה", "בו", "מקריבין", "כקריבין", "ומותר", "להדיוט", "ואסור", "לגבוה"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-sava» then decide ((attribution7.drop 2).take 3 = ["רב", "אחא", "סבא"]) else
  false

theorem criterion (initial : Prop) (matched : Prop) : (participant «rav-aha-sava» = true) ∧
    (comparisonDefeater «rav-ashi» initial True matched ↔ initial ∧ matched) := by
  refine ⟨by decide, ?_⟩
  unfold comparisonDefeater at *
  grind

theorem consequence (initial : Prop) (matched : Prop) : (participant «rav-aha-sava» = true) ∧
    (comparisonDefeater «rav-ashi» initial False matched ∧ ¬comparisonDefeater «rav-ashi» initial True matched ↔ initial ∧ ¬matched) := by
  refine ⟨by decide, ?_⟩
  unfold comparisonDefeater at *
  grind

end Talmud.ComparisonDefeater

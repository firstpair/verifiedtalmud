import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SuspendedException
open Catalog

/- SOURCE: Eruvin 16b:20.
MODELING: Use Rav’s reply to Tavla as a necessary condition on the suspended-partition exception. An ordinary ruin is assumed outside the water setting. -/

def reply (p : Person) (water : Prop) (permits : Prop) := p=rav ∧ (permits → water)

def ordinary (water : Prop) (ruin : Prop) := ruin → ¬water

def attribution20 : List String := ["רב", "אשי", "אמר", "מחיצה", "תלויה", "איבעיא", "ליה", "כדבעא", "מיניה", "רבי", "טבלא", "מרב", "מחיצה", "תלויה", "מהו", "שתתיר", "בחורבה", "א\"ל", "אין", "מחיצה", "תלויה", "מתרת", "אלא", "במים", "קל", "הוא", "שהקלו", "חכמים", "במים:"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution20.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-tavla» then decide ((attribution20.drop 9).take 2 = ["רבי", "טבלא"]) else
  false

theorem excludedSetting (water : Prop) (ruin : Prop) (permits : Prop) : (participant «rav-ashi» = true ∧
     participant «rabbi-tavla» = true) ∧
    (ordinary water ruin → reply rav water permits → ruin → ¬permits) := by
  refine ⟨by decide, ?_⟩
  unfold reply ordinary at *
  grind

theorem noSufficientCondition  : (participant «rav-ashi» = true ∧
     participant «rabbi-tavla» = true) ∧
    (reply rav True True ∧ reply rav True False ∧ ¬reply rav False True) := by
  refine ⟨by decide, ?_⟩
  unfold reply at *
  grind

end Talmud.SuspendedException

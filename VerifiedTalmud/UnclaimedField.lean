import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.UnclaimedField
open Catalog

/- SOURCE: Kiddushin 59a:6–8.
MODELING: Restrict Giddel's acquisition to a sale or accepted gift from the purchaser. The narrative records both refusal to sell and aversion to accepting a gift. -/

def avenues (p : Person) (sale : Prop) (gift : Prop) (accepts : Prop) (takes : Prop) := p=«rav-giddel» ∧ (takes ↔ sale ∨ gift ∧ accepts)

def attribution6 : List String := ["רב", "גידל", "הוה", "מהפיך", "בההיא", "ארעא", "אזל", "רבי", "אבא", "זבנה", "אזל", "רב", "גידל", "קבליה", "לרבי", "זירא", "אזל", "רבי", "זירא", "וקבליה", "לרב", "יצחק", "נפחא", "אמר", "ליה", "המתן", "עד", "שיעלה", "אצלנו", "לרגל", "כי", "סליק", "אשכחיה", "אמר", "ליה", "עני", "מהפך", "בחררה", "ובא", "אחר", "ונטלה", "הימנו", "מאי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution6.drop 6).take 3 = ["אזל", "רבי", "אבא"]) else
  if p = «rav-zera» then decide ((attribution6.drop 13).take 3 = ["קבליה", "לרבי", "זירא"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((attribution6.drop 20).take 3 = ["לרב", "יצחק", "נפחא"]) else
  false

theorem blockedTransfer (sale : Prop) (gift : Prop) (accepts : Prop) (takes : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yitzhak-nappaha» = true) ∧
    (avenues «rav-giddel» sale gift accepts takes → ¬sale → ¬accepts → ¬takes) := by
  refine ⟨by decide, ?_⟩
  unfold avenues at *
  grind

theorem necessaryChange (sale : Prop) (gift : Prop) (accepts : Prop) (takes : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yitzhak-nappaha» = true) ∧
    (avenues «rav-giddel» sale gift accepts takes → takes → (¬accepts → sale) ∧ (¬sale → gift ∧ accepts)) := by
  refine ⟨by decide, ?_⟩
  unfold avenues at *
  grind

end Talmud.UnclaimedField

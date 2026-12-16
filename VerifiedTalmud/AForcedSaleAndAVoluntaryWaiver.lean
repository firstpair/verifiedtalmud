import VerifiedTalmud.Catalog
/-! 53a:6. A sale can reflect urgent need for money. The flag tracks that specific explanation for preserving the sons’ entitlement. The waiver brings no price. The rhetorical question contrasts it with the unresolved sale without deciding the sale. -/
namespace Talmud.AForcedSaleAndAVoluntaryWaiver
open Catalog

def words : List String := ["אמר", "ליה", "השתא", "מוכרת", "קמיבעיא", "לי", "דאע\"ג", "דאיכא", "למימר", "זוזי", "אנסוה", "דאמינא", "כמאן", "דקא", "מחו", "לה", "מאה", "עוכלי", "בעוכלא", "מוחלת", "מיבעיא"]

abbrev pressure426 (sale urgent : Bool) := sale && urgent

theorem textualCase (u : Bool) :
    ((words.drop 2).take 4 = ["השתא", "מוכרת", "קמיבעיא", "לי"] ∧
     (words.drop 7).take 4 = ["דאיכא", "למימר", "זוזי", "אנסוה"]) ∧
    (pressure426 true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    ((words.drop 19).take 2 = ["מוחלת", "מיבעיא"]) ∧
    (pressure426 false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AForcedSaleAndAVoluntaryWaiver

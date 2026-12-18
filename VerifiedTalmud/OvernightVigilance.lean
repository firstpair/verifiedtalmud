import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59b:2. The concern is a mistaken inference from the presence of fats on the altar. Pappa assumes alert priests. -/
namespace Talmud.OvernightVigilance
open Catalog

def errorRisk (p : Person) (onTop vigilant : Bool) :=
  p = «rav-pappa» ∧ onTop = true ∧ vigilant = false
def attribution2 : List String := ["אמר", "ליה", "רב", "שמן", "בר", "אבא", "לרב", "פפא", "לדידך", "דאמרת", "מעלה", "ומלינה", "בראשו", "של", "מזבח", "קיימין", "ועבדינן", "מילתא", "לכהנים", "דאתו", "בה", "לידי", "תקלה", "דסברי", "דיומיה", "הוא", "ואתו", "לאקטורי", "אמר", "ליה", "כהנים", "זריזין", "הן"]

def participant (p : Person) : Bool :=
  if p = «rav-shemen-bar-abba» then decide ((attribution2.drop 2).take 4 = ["רב", "שמן", "בר", "אבא"]) else
  false

theorem safe (top : Bool) : (participant «rav-shemen-bar-abba» = true) ∧
    (¬ errorRisk «rav-pappa» top true) := by
  refine ⟨by decide, ?_⟩
  simp [errorRisk]
theorem reliance (v : Bool) : (participant «rav-shemen-bar-abba» = true) ∧
    ((¬ errorRisk «rav-pappa» true v) ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [errorRisk]

end Talmud.OvernightVigilance

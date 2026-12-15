import VerifiedTalmud.Catalog
/-! 41a:21. Represent garav as independently included and vary only the location relevant to the crack. Restrict to the comparison of the otherwise qualifying crack with a crack in flesh. -/
namespace Talmud.WhyGaravIsWrittenSeparately
open Catalog

def words : List String := ["וליכתב", "רחמנא", "חרוץ", "ולא", "בעי", "גרב", "ואמינא", "חרוץ", "דלא", "מאיס", "הוי", "מומא", "גרב", "דמאיס", "לא", "כל", "שכן", "כתב", "רחמנא", "גרב", "למימר", "דחרוץ", "במקום", "בשר", "לא", "הוי", "מומא:"]

abbrev counts (garav flesh : Bool) := garav || !flesh

theorem textualCase (f : Bool) :
    ((words.drop 7).take 10 = ["חרוץ", "דלא", "מאיס", "הוי", "מומא", "גרב", "דמאיס", "לא", "כל", "שכן"]) ∧
    (counts true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 17).take 10 = ["כתב", "רחמנא", "גרב", "למימר", "דחרוץ", "במקום", "בשר", "לא", "הוי", "מומא:"]) ∧
    (counts true f ≠ counts false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhyGaravIsWrittenSeparately

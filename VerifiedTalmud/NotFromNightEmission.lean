import VerifiedTalmud.Catalog
/-! 25a:11–12. Cause. Not other cause. -/
namespace Talmud.NotFromNightEmission
open Catalog

def paragraph11 : List String := ["וכי", "תימא", "למגע", "לא", "אצטריך", "ק\"ו", "דלא", "גרע", "מגברא", "טהור", "איצטריך", "סד\"א", "(דברים", "כג,", "יא)", "מקרה", "לילה", "כתיב", "מי", "שקריו", "גורם", "לו", "יצא", "זה", "שאין", "קריו", "גורם", "לו", "אלא", "דבר", "אחר", "גרם", "לו", "קמ\"ל"]
def paragraph12 : List String := ["מידי", "ולא", "ד\"א", "כתיב"]

def words : List String := paragraph11 ++ paragraph12
abbrev pure5340 : Bool := false

theorem textualCase  :
    ((words.drop 18).take 4 = ["מי", "שקריו", "גורם", "לו"]) ∧
    (pure5340 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 4 = ["מידי", "ולא", "ד\"א", "כתיב"]) ∧
    (pure5340 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotFromNightEmission

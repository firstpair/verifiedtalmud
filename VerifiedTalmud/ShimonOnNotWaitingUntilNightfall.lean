import VerifiedTalmud.Catalog
/-! 68b:1. The whole night remains available. The two flags indicate immediate performance and performance during the following night. Rabbi Shimon singles out performance at the proper time. Waiting until nightfall gives a valid but deferred performance in the case described. -/
namespace Talmud.ShimonOnNotWaitingUntilNightfall
open Catalog

def words : List String := ["והקטר", "חלביו", "וכו':", "תניא", "אמר", "רבי", "שמעון", "בא", "וראה", "כמה", "חביבה", "מצוה", "בשעתה", "שהרי", "הקטר", "חלבים", "ואברים", "ופדרים", "כשרים", "כל", "הלילה", "ואין", "ממתינים", "להם", "עד", "שתחשך:"]

abbrev validTime (immediate duringNight : Bool) := immediate || duringNight
abbrev preferredTime (immediate : Bool) := immediate

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 7 = ["הקטר", "חלבים", "ואברים", "ופדרים", "כשרים", "כל", "הלילה"]) ∧
    (validTime false true = true ∧ validTime true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["כמה", "חביבה", "מצוה", "בשעתה"] ∧
     (words.drop 21).take 5 = ["ואין", "ממתינים", "להם", "עד", "שתחשך:"]) ∧
    (validTime false n = true ∧ preferredTime false = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ShimonOnNotWaitingUntilNightfall

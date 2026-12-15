import VerifiedTalmud.Catalog
/-! 29a:4–5. Sum the target yields in seah across days, treating the quantities as estimates of coals from the second arrangement. Each seven-day block has six ordinary arrangements and one enlarged for the frankincense. -/
namespace Talmud.CoalYieldOfTheSecondArrangement
open Catalog

def paragraph4 : List String := ["בררו", "משם", "עצי", "תאנה", "יפים", "סידר", "את", "המערכה", "שניה", "לקטורת", "כנגד", "מערבית", "דרומית", "משוך", "מן", "הקרן", "כלפי", "צפון", "ארבע", "אמות"]
def paragraph5 : List String := ["בעומד", "חמש", "סאין", "גחלים", "ובשבת", "בעומד", "שמונה", "סאין", "גחלים", "ששם", "היו", "נותנים", "שני", "בזיכי", "לבונה", "של", "לחם", "הפנים", "האברים", "והפדרים", "שלא", "(היו)", "נתעכלו", "מבערב", "מחזירין", "אותן", "למערכה", "והציתו", "שתי", "מערכות", "באש", "ירדו", "ובאו", "להם", "ללשכת", "הגזית:"]

def words : List String := paragraph4 ++ paragraph5
abbrev coalTarget (ordinary shabbat : Nat) := 5 * ordinary + 8 * shabbat

theorem textualCase (d s : Nat) :
    ((words.drop 5).take 5 = ["סידר", "את", "המערכה", "שניה", "לקטורת"] ∧
     (words.drop 20).take 9 = ["בעומד", "חמש", "סאין", "גחלים", "ובשבת", "בעומד", "שמונה", "סאין", "גחלים"]) ∧
    (coalTarget d s = 5 * (d+s) + 3*s) := by
  refine ⟨by decide, ?_⟩
  unfold coalTarget; omega

theorem consequence (w : Nat) :
    ((words.drop 24).take 14 = ["ובשבת", "בעומד", "שמונה", "סאין", "גחלים", "ששם", "היו", "נותנים", "שני", "בזיכי", "לבונה", "של", "לחם", "הפנים"]) ∧
    (coalTarget (6*w) w = 38*w) := by
  refine ⟨by decide, ?_⟩
  unfold coalTarget; omega

end Talmud.CoalYieldOfTheSecondArrangement

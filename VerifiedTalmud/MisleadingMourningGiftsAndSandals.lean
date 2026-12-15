import VerifiedTalmud.Catalog
/-! 94a:13–14. Restrict this comparison to the jug brought to mourners. Treat danger as a separate reason under the stated sale conditions. -/
namespace Talmud.MisleadingMourningGiftsAndSandals
open Catalog

def paragraph13 : List String := ["ת\"ר", "לא", "ילך", "אדם", "לבית", "האבל", "ובידו", "לגין", "המתקשקש", "ולא", "ימלאנו", "מים", "מפני", "שמתעהו", "ואם", "יש", "שם", "חבר", "עיר", "מותר"]
def paragraph14 : List String := ["ת\"ר", "לא", "ימכור", "אדם", "לחבירו", "סנדל", "של", "מתה", "בכלל", "של", "חיה", "שחוטה", "מפני", "ב'", "דברים", "א'", "מפני", "שמתעהו", "וא'", "מפני", "הסכנה"]

def words : List String := paragraph13 ++ paragraph14
abbrev jugBar (misleading assembly : Bool) := misleading && !assembly
abbrev sandalBar (misleading danger : Bool) := misleading || danger

theorem textualCase (m : Bool) :
    ((words.drop 9).take 11 = ["ולא", "ימלאנו", "מים", "מפני", "שמתעהו", "ואם", "יש", "שם", "חבר", "עיר", "מותר"]) ∧
    (jugBar m false ≠ jugBar m true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 25).take 7 = ["סנדל", "של", "מתה", "בכלל", "של", "חיה", "שחוטה"] ∧
     (words.drop 35).take 6 = ["א'", "מפני", "שמתעהו", "וא'", "מפני", "הסכנה"]) ∧
    (sandalBar false d = d ∧ sandalBar true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MisleadingMourningGiftsAndSandals

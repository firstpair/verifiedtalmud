import VerifiedTalmud.Catalog
/-! 53b:1. Cannot carry. Eating. -/
namespace Talmud.CarryingMeansEating
open Catalog

def words : List String := ["אפילו", "בירושלים", "שנא'", "(דברים", "יד,", "כד)", "כי", "לא", "תוכל", "שאתו", "ואין", "שאת", "אלא", "אכילה", "שנאמר", "(בראשית", "מג,", "לד)", "וישא", "משאת", "מאת", "פניו"]

abbrev eating4502 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["כי", "לא", "תוכל", "שאתו"]) ∧
    (eating4502 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["ואין", "שאת", "אלא", "אכילה"]) ∧
    (eating4502 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingMeansEating

import VerifiedTalmud.Catalog
/-! 46a:1–2. Believed by miggo. Not seen. -/
namespace Talmud.CraftsmanBelievedOnWage
open Catalog

def paragraph1 : List String := ["אלא", "לאו", "דליכא", "עדים", "וקתני", "אומן", "מהימן", "מיגו", "דאי", "בעי", "א\"ל", "לקוחה", "היא", "בידי", "מהימן", "נמי", "אאגריה"]
def paragraph2 : List String := ["לא", "לעולם", "דליכא", "עדים", "והוא", "דלא", "ראה"]

def words : List String := paragraph1 ++ paragraph2
abbrev believed4088 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 10 = ["מיגו", "דאי", "בעי", "א\"ל", "לקוחה", "היא", "בידי", "מהימן", "נמי", "אאגריה"]) ∧
    (believed4088 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["והוא", "דלא", "ראה"]) ∧
    (believed4088 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CraftsmanBelievedOnWage

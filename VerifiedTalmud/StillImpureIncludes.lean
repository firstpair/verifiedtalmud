import VerifiedTalmud.Catalog
/-! 8b:2. Tevul yom. From still. -/
namespace Talmud.StillImpureIncludes
open Catalog

def words : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "טמא", "יהיה", "לרבות", "טבול", "יום", "טומאתו", "בו", "לרבות", "מחוסר", "כיפורים", "א\"ל", "אנא", "מעוד", "(טומאתו)", "קא", "אמינא"]

abbrev includes4942 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["טמא", "יהיה", "לרבות", "טבול", "יום"]) ∧
    (includes4942 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["אנא", "מעוד", "(טומאתו)", "קא", "אמינא"]) ∧
    (includes4942 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StillImpureIncludes

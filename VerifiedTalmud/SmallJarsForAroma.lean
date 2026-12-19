import VerifiedTalmud.Catalog
/-! 86b:13–14. Small. Not to the brim. -/
namespace Talmud.SmallJarsForAroma
open Catalog

def paragraph13 : List String := ["ולא", "כונסין", "אותו", "בחצבין", "גדולים", "אלא", "בחביות", "קטנות", "ואינו", "ממלא", "את", "החבית", "עד", "פיה", "כדי", "שיהא", "ריחו", "נודף"]
def paragraph14 : List String := ["אינו", "מביא", "מפיה", "מפני"]

def words : List String := paragraph13 ++ paragraph14
abbrev fill4117 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 3 = ["אלא", "בחביות", "קטנות"]) ∧
    (fill4117 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 10 = ["ואינו", "ממלא", "את", "החבית", "עד", "פיה", "כדי", "שיהא", "ריחו", "נודף"]) ∧
    (fill4117 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmallJarsForAroma

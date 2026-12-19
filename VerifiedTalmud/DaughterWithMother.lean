import VerifiedTalmud.Catalog
/-! 103a:1–2. With her mother. Both may not say. -/
namespace Talmud.DaughterWithMother
open Catalog

def paragraph1 : List String := ["מאי", "למקום", "שאמה", "שמעת", "מינה", "בת", "אצל", "האם", "לא", "שנא", "גדולה", "ולא", "שנא", "קטנה:"]
def paragraph2 : List String := ["לא", "יאמרו", "שניהם", "וכו':"]

def words : List String := paragraph1 ++ paragraph2
abbrev withMother3851 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 9 = ["בת", "אצל", "האם", "לא", "שנא", "גדולה", "ולא", "שנא", "קטנה:"]) ∧
    (withMother3851 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["לא", "יאמרו", "שניהם", "וכו':"]) ∧
    (withMother3851 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterWithMother

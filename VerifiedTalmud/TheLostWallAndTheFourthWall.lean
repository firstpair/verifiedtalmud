import VerifiedTalmud.Catalog
/-! 44a:13–15. In the stated sukka configuration three intact walls already suffice. Index the proposed wall by its ordinal number. Read the significant fallen wall as one whose loss takes the structure below the threshold for a mere addition. -/
namespace Talmud.TheLostWallAndTheFourthWall
open Catalog

def paragraph13 : List String := ["אלא", "אליבא", "דרבנן", "אימר", "דאמרי", "רבנן", "להוסיף", "לכתחילה", "מי", "אמור"]
def paragraph14 : List String := ["אלא", "הא", "והא", "רבנן", "וכלים", "אכלים", "ל\"ק", "הא", "בדופן", "שלישית", "הא", "בדופן", "רביעית"]
def paragraph15 : List String := ["דיקא", "נמי", "דקתני", "נפל", "דופנה", "שמע", "מינה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev addition (existing : Nat) := 3 ≤ existing
abbrev restored (beforeLoss : Nat) := addition (beforeLoss - 1)

theorem textualCase (n : Nat) :
    ((words.drop 3).take 7 = ["אימר", "דאמרי", "רבנן", "להוסיף", "לכתחילה", "מי", "אמור"] ∧
     (words.drop 17).take 6 = ["הא", "בדופן", "שלישית", "הא", "בדופן", "רביעית"]) ∧
    (addition n ↔ 4 ≤ n+1) := by
  refine ⟨by decide, ?_⟩
  unfold addition
  omega

theorem consequence  :
    ((words.drop 23).take 7 = ["דיקא", "נמי", "דקתני", "נפל", "דופנה", "שמע", "מינה"]) ∧
    (¬ restored 3 ∧ restored 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLostWallAndTheFourthWall

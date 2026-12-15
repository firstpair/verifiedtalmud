import VerifiedTalmud.Catalog
/-! 11a:11–12. He levels with his thumb above and his little finger below; both are needed. There are also pinching the bird’s nape and scooping the incense, so it is one of three hard rites. -/
namespace Talmud.LevelingThePanMealOffering
open Catalog

def paragraph11 : List String := ["במחבת", "ובמרחשת", "מוחק", "בגודלו", "מלמעלה", "ובאצבעו", "קטנה", "מלמטה", "וזו", "היא", "עבודה", "קשה", "שבמקדש"]
def paragraph12 : List String := ["זהו", "ותו", "לא", "והאיכא", "מליקה", "והאיכא", "חפינה", "אלא", "זו", "היא", "אחת", "מעבודות", "קשות", "שבמקדש"]

def words : List String := paragraph11 ++ paragraph12
abbrev levels (thumbAbove littleBelow : Bool) : Bool := thumbAbove && littleBelow
abbrev hardRites (xs : List String) : Nat := xs.length

theorem textualCase  :
    ((words.drop 2).take 6 = ["מוחק", "בגודלו", "מלמעלה", "ובאצבעו", "קטנה", "מלמטה"]) ∧
    (levels true true = true ∧ levels true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["והאיכא", "מליקה", "והאיכא", "חפינה"]) ∧
    (hardRites ["מחיקה", "מליקה", "חפינה"] = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevelingThePanMealOffering

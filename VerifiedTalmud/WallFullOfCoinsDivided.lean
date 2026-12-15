import VerifiedTalmud.Catalog
/-! 26a:5–6. The homeowner and the finder divide them; the point is the case where they slope toward one side. The first flag is that the wall is full; the second that the coins slope to one side. Then even if found inside the house the items belong to the finder. The first flag is that the house was rented to others; the second that the item was found inside. -/
namespace Talmud.WallFullOfCoinsDivided
open Catalog

def paragraph5 : List String := ["תנא", "אם", "היה", "כותל", "ממולא", "מהן", "חולקין", "פשיטא", "לא", "צריכא", "דמשפע", "בחד", "גיסא", "מהו", "דתימא", "אשתפוכי", "אישתפוך", "קמ\"ל:"]
def paragraph6 : List String := ["אם", "היה", "משכירו", "לאחרים", "אפילו", "(מצא)", "בתוך", "הבית", "הרי", "אלו", "שלו:", "ואמאי", "ליזיל", "בתר", "בתרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev divide (wallFull : Bool) (slopesOneSide : Bool) : Bool := wallFull && !slopesOneSide
abbrev finderKeeps (rentedToOthers : Bool) (foundInside : Bool) : Bool := rentedToOthers || !foundInside

theorem textualCase (f : Bool) :
    ((words.drop 0).take 7 = ["תנא", "אם", "היה", "כותל", "ממולא", "מהן", "חולקין"]) ∧
    (divide true false = true ∧ divide f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    ((words.drop 18).take 10 = ["אם", "היה", "משכירו", "לאחרים", "אפילו", "(מצא)", "בתוך", "הבית", "הרי", "אלו"]) ∧
    (finderKeeps true i = true ∧ finderKeeps false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WallFullOfCoinsDivided

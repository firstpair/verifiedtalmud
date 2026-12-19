import VerifiedTalmud.Catalog
/-! 43b:3–4. Head like a mallet. Like a hammer. -/
namespace Talmud.HeadShapesOfFirstborn
open Catalog

def paragraph3 : List String := ["כילון", "דדמי", "רישיה", "לאכלא:", "לפתא", "דדמי", "רישיה", "לגדגלידא", "דליפתא", "תנא", "וצוארו", "עומד", "באמצע", "ראשו:"]
def paragraph4 : List String := ["מקבן", "דדמי", "רישיה", "למקבן:", "ושראשו", "שקוט", "מלפניו:", "וסקיפת", "מאחוריו", "כדאמרי", "אינשי", "שקיל", "פיסא", "תנא", "וצוארו", "שקוט", "ושמוט", "שקוט", "דחביא", "מחבא", "שמוט", "דאריך", "ושמוט:"]

def words : List String := paragraph3 ++ paragraph4
abbrev blemish4279 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["כילון", "דדמי", "רישיה", "לאכלא:"]) ∧
    (blemish4279 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["מקבן", "דדמי", "רישיה", "למקבן:"]) ∧
    (blemish4279 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadShapesOfFirstborn

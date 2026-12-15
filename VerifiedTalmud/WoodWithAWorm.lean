import VerifiedTalmud.Catalog
/-! 101a:9–10. The first flag marks a pure item, the second that it is readily available. Pure consecrated items are generally redeemed; these are not because they are scarce. The flags are as above. Any wood with a worm is unfit for the altar, so fit wood is scarce and is not redeemed even when pure. -/
namespace Talmud.WoodWithAWorm
open Catalog

def paragraph9 : List String := ["לא", "לעולם", "אימא", "לך", "טהורין", "בעלמא", "נפדין", "והני", "משום", "דלא", "שכיחי", "הוא"]
def paragraph10 : List String := ["בשלמא", "לבונה", "וכלי", "שרת", "לא", "שכיחי", "אלא", "עצים", "מישכח", "שכיחי", "עצים", "נמי", "כיון", "דאמר", "מר", "כל", "עץ", "שנמצא", "בו", "תולעת", "פסול", "לגבי", "מזבח", "הילכך", "לא", "שכיחי"]

def words : List String := paragraph9 ++ paragraph10
abbrev redeemable (pure readilyAvailable : Bool) : Bool := pure && readilyAvailable

theorem textualCase (a : Bool) :
    ((words.drop 4).take 8 = ["טהורין", "בעלמא", "נפדין", "והני", "משום", "דלא", "שכיחי", "הוא"]) ∧
    (redeemable true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 8 = ["כל", "עץ", "שנמצא", "בו", "תולעת", "פסול", "לגבי", "מזבח"]) ∧
    (redeemable p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WoodWithAWorm

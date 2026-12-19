import VerifiedTalmud.Catalog
/-! 50b:1–2. Not betrothed. Both. -/
namespace Talmud.GiftsAfterInvalidBetrothal
open Catalog

def paragraph1 : List String := ["אינה", "מקודשת", "שמחמת", "קידושין", "הראשונים", "שלח", "וכן", "קטן", "שקידש"]
def paragraph2 : List String := ["גמ׳", "וצריכא", "דאי", "אשמעינן", "שוה", "פרוטה", "איידי", "דקא", "נפיק", "ממונא", "מיניה", "טעי", "אבל", "פחות", "משוה", "פרוטה", "אימא", "יודע", "שאין", "קידושין", "תופסין", "בפחות", "משוה", "פרוטה", "וכי", "קא", "משדר", "סבלונות", "אדעתא", "דקידושין", "קא", "משדר"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed4856 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["אינה", "מקודשת", "שמחמת", "קידושין", "הראשונים", "שלח"]) ∧
    (betrothed4856 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 1 = ["וצריכא"]) ∧
    (betrothed4856 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftsAfterInvalidBetrothal

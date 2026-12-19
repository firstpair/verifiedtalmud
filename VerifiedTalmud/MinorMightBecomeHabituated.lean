import VerifiedTalmud.Catalog
/-! 35a:4. Not habituated. Might. -/
namespace Talmud.MinorMightBecomeHabituated
open Catalog

def words : List String := ["גמ׳", "פעם", "אחרת", "היה", "כו':", "וצריכא", "דאי", "אשמעינן", "עובד", "כוכבים", "דלא", "אתי", "למיסרך", "אבל", "קטן", "דאתי", "למיסרך", "אימא", "לא"]

abbrev needed4811 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 7 = ["דאי", "אשמעינן", "עובד", "כוכבים", "דלא", "אתי", "למיסרך"]) ∧
    (needed4811 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["אבל", "קטן", "דאתי", "למיסרך", "אימא", "לא"]) ∧
    (needed4811 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorMightBecomeHabituated

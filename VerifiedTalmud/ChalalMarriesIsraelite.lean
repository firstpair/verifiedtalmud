import VerifiedTalmud.Catalog
/-! 77a:7. Disqualified. Parallel. -/
namespace Talmud.ChalalMarriesIsraelite
open Catalog

def words : List String := ["חלל", "שנשא", "בת", "ישראל", "בתו", "פסולה", "הא", "תנא", "ליה", "רישא", "בת", "חלל", "זכר", "פסולה", "מן", "הכהונה", "לעולם", "איידי", "דתנא", "רישא", "ישראל", "שנשא", "חללה", "תנא", "נמי", "סיפא", "חלל", "שנשא", "בת", "ישראל"]

abbrev disqualified4777 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["חלל", "שנשא", "בת", "ישראל", "בתו", "פסולה"]) ∧
    (disqualified4777 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["איידי", "דתנא", "רישא"]) ∧
    (disqualified4777 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChalalMarriesIsraelite

import VerifiedTalmud.Catalog
/-! 51b:5. The flag says whether one follows Beit Shammai. His wife stays; the other leaves. -/
namespace Talmud.ShammaiSourceThreeBrothers
open Catalog

def words : List String := ["ב\"ש", "דתנן", "שלשה", "אחין", "שנים", "מהם", "נשואין", "לשתי", "אחיות", "ואחד", "מופנה", "מת", "אחד", "מבעלי", "אחיות", "ועשה", "בה", "מופנה", "מאמר", "ואח\"כ", "מת", "אחיו", "השני", "ב\"ש", "אומרים", "אשתו", "עמו", "והלזו", "תצא", "משום", "אחות", "אשה"]

abbrev keeps3043 (shammai : Bool) : Bool := shammai

theorem textualCase  :
    ((words.drop 2).take 9 = ["שלשה", "אחין", "שנים", "מהם", "נשואין", "לשתי", "אחיות", "ואחד", "מופנה"]) ∧
    (keeps3043 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 9 = ["ב\"ש", "אומרים", "אשתו", "עמו", "והלזו", "תצא", "משום", "אחות", "אשה"]) ∧
    (keeps3043 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaiSourceThreeBrothers

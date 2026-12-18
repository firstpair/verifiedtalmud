import VerifiedTalmud.Catalog
/-! 109a:15. Job 24:7. Job 21:32. -/
namespace Talmud.NakedWithoutClothing
open Catalog

def words : List String := ["(איוב", "כד,", "י)", "ערום", "הלכו", "מבלי", "לבוש", "ואין", "כסות", "בקרה", "חמור", "יתומים", "ינהגו", "יחבלו", "שור", "אלמנה", "גבולות", "ישיגו", "עדר", "גזלו", "וירעו", "(איוב", "כא,", "לב)", "והוא", "לקברות", "יובל", "ועל", "גדיש", "ישקוד"]

abbrev verses2565 : List String := ["Job 24:7","Job 24:3","Job 24:2","Job 21:32"]

theorem textualCase  :
    ((words.drop 3).take 7 = ["ערום", "הלכו", "מבלי", "לבוש", "ואין", "כסות", "בקרה"]) ∧
    (verses2565.head? = some "Job 24:7") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["והוא", "לקברות", "יובל", "ועל", "גדיש", "ישקוד"]) ∧
    (verses2565.getLast? = some "Job 21:32") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NakedWithoutClothing

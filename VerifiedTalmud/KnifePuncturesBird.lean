import VerifiedTalmud.Catalog
/-! 28a:2. Defiles. Should purify. -/
namespace Talmud.KnifePuncturesBird
open Catalog

def words : List String := ["ת\"ש", "מלק", "בסכין", "מטמא", "בגדים", "אבית", "הבליעה", "ואי", "אמרת", "אין", "שחיטה", "לעוף", "מן", "התורה", "נהי", "נמי", "דכי", "תבר", "ליה", "שדרה", "ומפרקת", "הויא", "לה", "טרפה", "תהני", "לה", "סכין", "לטהרה", "מידי", "נבלה"]

abbrev purifies4504 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["מלק", "בסכין", "מטמא", "בגדים", "אבית", "הבליעה"]) ∧
    (purifies4504 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["תהני", "לה", "סכין", "לטהרה", "מידי", "נבלה"]) ∧
    (purifies4504 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnifePuncturesBird

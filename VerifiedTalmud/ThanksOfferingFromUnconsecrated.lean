import VerifiedTalmud.Catalog
/-! 82a:10–11. The flag says whether the offering comes as an obligation. Always from unconsecrated money. -/
namespace Talmud.ThanksOfferingFromUnconsecrated
open Catalog

def paragraph10 : List String := ["מתני׳", "מנין", "לאומר", "הרי", "עלי", "תודה", "שלא", "יביא", "אלא", "מן", "החולין", "תלמוד", "לומר", "(דברים", "טז,", "ב)", "וזבחת", "פסח", "לה'", "אלהיך", "צאן", "ובקר", "והלא", "פסח", "אין", "בא", "אלא", "מן", "הכבשים", "ומן", "העזים", "אם", "כן", "מה", "תלמוד", "לומר", "צאן", "ובקר", "להקיש", "כל", "הבא", "מן", "הצאן", "ומן", "הבקר", "לפסח", "מה", "פסח", "דבר", "שבחובה", "ואין", "בא", "אלא", "מן", "החולין", "אף", "כל", "דבר", "שבחובה", "אין", "בא", "אלא", "מן", "החולין"]
def paragraph11 : List String := ["לפיכך", "האומר", "הרי", "עלי", "תודה", "הרי", "עלי", "שלמים", "הואיל", "ובאין", "חובה", "לא", "יביאו", "אלא", "מן", "החולין", "ונסכים", "בכל", "מקום", "לא", "יביאו", "אלא", "מן", "החולין:"]

def words : List String := paragraph10 ++ paragraph11
abbrev unconsecrated2324 (obligation : Bool) := obligation

theorem textualCase  :
    ((words.drop 72).take 8 = ["הואיל", "ובאין", "חובה", "לא", "יביאו", "אלא", "מן", "החולין"]) ∧
    (unconsecrated2324 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 80).take 8 = ["ונסכים", "בכל", "מקום", "לא", "יביאו", "אלא", "מן", "החולין:"]) ∧
    (unconsecrated2324 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksOfferingFromUnconsecrated

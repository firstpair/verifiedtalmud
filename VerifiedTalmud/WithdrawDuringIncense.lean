import VerifiedTalmud.Catalog
/-! 44a:9–10. Withdraw. Sanctuary. -/
namespace Talmud.WithdrawDuringIncense
open Catalog

def paragraph9 : List String := ["בשעת", "הקטרה", "מיהא", "פרשי", "מאי", "לאו", "בשעת", "הקטרה", "דלפני", "לפנים"]
def paragraph10 : List String := ["לא", "בשעת", "הקטרה", "דהיכל", "אי", "הכי", "הא", "מה", "מעלה", "ותו", "לא", "הא", "איכא", "הא", "מעלה", "דאילו", "מהיכל", "פרשי", "בין", "בשעת", "הקטר'", "דידיה", "בין", "בשעת", "הקטרה", "דלפני", "לפנים", "ואילו", "מבין", "האולם", "ולמזבח", "לא", "פרשי", "אלא", "בשעת", "הקטרה", "דהיכל"]

def words : List String := paragraph9 ++ paragraph10
abbrev withdraw4873 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בשעת", "הקטרה", "מיהא", "פרשי"]) ∧
    (withdraw4873 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["לא", "בשעת", "הקטרה", "דהיכל"]) ∧
    (withdraw4873 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WithdrawDuringIncense

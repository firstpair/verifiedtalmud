import VerifiedTalmud.Catalog
/-! 26b:8. By pulling. Recipient absent. -/
namespace Talmud.RecipientAbsent
open Catalog

def words : List String := ["ואלא", "מאי", "לדמי", "ניקנינהו", "ניהליה", "במשיכה", "אלא", "דליתיה", "למקבל", "מתנה", "ה\"נ", "דליתיה", "למקבל", "מתנה"]

abbrev absent4207 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואלא", "מאי", "לדמי", "ניקנינהו", "ניהליה", "במשיכה"]) ∧
    (absent4207 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["ה\"נ", "דליתיה", "למקבל", "מתנה"]) ∧
    (absent4207 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RecipientAbsent

import VerifiedTalmud.Catalog
/-! 22b:5. The flag says whether the creditor is Jewish. A Jewish creditor. -/
namespace Talmud.JewishCreditorObeys
open Catalog

def words : List String := ["ת\"ש", "על", "מנת", "ליתן", "לאשה", "כתובתה", "ולבעל", "חוב", "חובו", "במאי", "עסקינן", "אילימא", "בב\"ח", "עובד", "כוכבים", "מי", "ציית", "אלא", "פשיטא", "בבעל", "חוב", "ישראל"]

abbrev complies3391 (jewish : Bool) : Bool := jewish

theorem textualCase  :
    ((words.drop 11).take 6 = ["אילימא", "בב\"ח", "עובד", "כוכבים", "מי", "ציית"]) ∧
    (complies3391 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["אלא", "פשיטא", "בבעל", "חוב", "ישראל"]) ∧
    (complies3391 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JewishCreditorObeys

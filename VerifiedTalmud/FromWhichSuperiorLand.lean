import VerifiedTalmud.Catalog
/-! 77b:9. The flag says whether the creditor’s rule of middle land applies. A creditor collects from middle-quality land. -/
namespace Talmud.FromWhichSuperiorLand
open Catalog

def words : List String := ["אמר", "מר", "מהיכן", "מגביהו", "מן", "העידית", "קא", "ס\"ד", "מעידית", "דנכסיו", "ולא", "יהא", "אלא", "ב\"ח", "ותנן", "ב\"ח", "דינו", "בבינונית", "ועוד", "הא", "ארעא", "דיהיב", "זוזי"]

abbrev fromSuperior2735 (creditorRule : Bool) : Bool := !creditorRule

theorem textualCase  :
    ((words.drop 2).take 4 = ["מהיכן", "מגביהו", "מן", "העידית"]) ∧
    (fromSuperior2735 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["ותנן", "ב\"ח", "דינו", "בבינונית"]) ∧
    (fromSuperior2735 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromWhichSuperiorLand

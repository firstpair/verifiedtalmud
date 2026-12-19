import VerifiedTalmud.Catalog
/-! 41a:2. Not necessary. He pays on his word. -/
namespace Talmud.SeducedNotNecessary
open Catalog

def words : List String := ["גמ׳", "וליתני", "אנסתי", "לא", "מבעיא", "קאמר", "לא", "מבעיא", "אנסתי", "דלא", "קא", "פגים", "לה", "דמשלם", "בושת", "ופגם", "על", "פי", "עצמו", "אבל", "פתיתי", "דקא", "פגים", "לה", "אימא", "לא", "משלם", "על", "פי", "עצמו", "קא", "משמע", "לן"]

abbrev pays3973 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["גמ׳", "וליתני", "אנסתי"]) ∧
    (pays3973 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 14 = ["אבל", "פתיתי", "דקא", "פגים", "לה", "אימא", "לא", "משלם", "על", "פי", "עצמו", "קא", "משמע", "לן"]) ∧
    (pays3973 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeducedNotNecessary

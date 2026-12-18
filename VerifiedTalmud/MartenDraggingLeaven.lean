import VerifiedTalmud.Catalog
/-! 9a:1–2. The flag says whether he saw it drag. Search again. -/
namespace Talmud.MartenDraggingLeaven
open Catalog

def paragraph1 : List String := ["מתני׳", "אין", "חוששין", "שמא", "גיררה", "חולדה", "מבית", "לבית", "וממקום", "למקום", "דא\"כ", "מחצר", "לחצר", "ומעיר", "לעיר", "אין", "לדבר", "סוף:"]
def paragraph2 : List String := ["גמ׳", "טעמ'", "דלא", "חזינא", "דשקל", "הא", "חזינא", "דשקל", "חיישינן", "ובעי", "בדיקה"]

def words : List String := paragraph1 ++ paragraph2
abbrev search3212 (sawIt : Bool) : Bool := sawIt

theorem textualCase  :
    ((words.drop 0).take 8 = ["מתני׳", "אין", "חוששין", "שמא", "גיררה", "חולדה", "מבית", "לבית"]) ∧
    (search3212 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["הא", "חזינא", "דשקל", "חיישינן", "ובעי", "בדיקה"]) ∧
    (search3212 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MartenDraggingLeaven

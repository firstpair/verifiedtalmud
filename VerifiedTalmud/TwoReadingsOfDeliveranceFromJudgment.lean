import VerifiedTalmud.Catalog
/-! 102b:10–11. Affliction is treated as the ground for deliverance from judgment in the reply. Fear replaces affliction as the ground. The saving sense of the verb remains common to both replies. -/
namespace Talmud.TwoReadingsOfDeliveranceFromJudgment
open Catalog

def paragraph10 : List String := ["והכתיב", "(איוב", "לו,", "טו)", "יחלץ", "עני", "בעניו", "בשכר", "עניו", "יחלצו", "מדינה", "של", "גיהנם"]
def paragraph11 : List String := ["אלא", "הא", "דכתיב", "(תהלים", "לד,", "ח)", "חונה", "מלאך", "ה'", "סביב", "ליראיו", "ויחלצם", "בשכר", "יראיו", "יחלצם", "מדינה", "של", "גיהנם"]

def words : List String := paragraph10 ++ paragraph11
abbrev deliver492 (psalm : Bool) := (if psalm then "fear" else "affliction","deliverance from judgment")

theorem textualCase  :
    ((words.drop 4).take 9 = ["יחלץ", "עני", "בעניו", "בשכר", "עניו", "יחלצו", "מדינה", "של", "גיהנם"]) ∧
    (deliver492 false = ("affliction","deliverance from judgment")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["בשכר", "יראיו", "יחלצם", "מדינה", "של", "גיהנם"]) ∧
    ((deliver492 true).1 ≠ (deliver492 false).1 ∧ (deliver492 true).2 = (deliver492 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfDeliveranceFromJudgment

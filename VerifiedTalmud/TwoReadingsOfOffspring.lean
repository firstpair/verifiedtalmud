import VerifiedTalmud.Catalog
/-! 64b:7–8. The same offspring term follows two different introductory forms. The reply assigns the second to a separate exposition. The second exposition includes offspring of a prohibited union while preserving the case already covered. Other legal conditions are fixed. -/
namespace Talmud.TwoReadingsOfOffspring
open Catalog

def paragraph7 : List String := ["תנא", "פתח", "בכי", "מזרעו", "וסליק", "בתתו", "מזרעו"]
def paragraph8 : List String := ["דרשה", "אחרינא", "הוא", "זרעו", "אין", "לי", "אלא", "זרע", "כשר", "זרע", "פסול", "מנין", "ת\"ל", "בתתו", "מזרעו"]

def words : List String := paragraph7 ++ paragraph8
abbrev included142 (unrestrictedLineage expanded : Bool) := unrestrictedLineage || expanded

theorem textualCase  :
    ((words.drop 0).take 7 = ["תנא", "פתח", "בכי", "מזרעו", "וסליק", "בתתו", "מזרעו"] ∧
     (words.drop 7).take 3 = ["דרשה", "אחרינא", "הוא"]) ∧
    ((paragraph7.drop 2).take 2 = ["בכי","מזרעו"] ∧ paragraph7.drop 5 = ["בתתו","מזרעו"] ∧ paragraph8.take 3 = ["דרשה","אחרינא","הוא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 11).take 8 = ["אין", "לי", "אלא", "זרע", "כשר", "זרע", "פסול", "מנין"] ∧
     (words.drop 19).take 3 = ["ת\"ל", "בתתו", "מזרעו"]) ∧
    (included142 u false ≠ included142 u true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TwoReadingsOfOffspring

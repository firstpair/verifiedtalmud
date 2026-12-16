import VerifiedTalmud.Catalog
/-! 78a:6–7. The first coordinate denotes dissolution and the second annulment. The authority of the sage and that of the husband are complementary in the cited reading. The opening formula is shared. The second passage contrasts liability for the two rites outside the courtyard, with the negative attached to the latter rite. -/
namespace Talmud.TwoExclusiveReadingsOfThisThing
open Catalog

def paragraph6 : List String := ["זה", "הדבר", "בפרשת", "נדרים", "למאי", "כתיב", "לומר", "חכם", "מתיר", "ואין", "בעל", "מתיר", "בעל", "מפר", "ואין", "חכם", "מפר"]
def paragraph7 : List String := ["זה", "הדבר", "בשחוטי", "חוץ", "למאי", "כתיב", "לומר", "על", "השחיטה", "חייב", "ואין", "חייב", "על", "המליקה"]

def words : List String := paragraph6 ++ paragraph7
inductive Actor181 where | sage | husband deriving DecidableEq
abbrev power181 (a : Actor181) := (a == .sage, a == .husband)

theorem textualCase (a : Actor181) :
    ((words.drop 7).take 10 = ["חכם", "מתיר", "ואין", "בעל", "מתיר", "בעל", "מפר", "ואין", "חכם", "מפר"]) ∧
    ((power181 a).1 ≠ (power181 a).2 ∧ ((power181 a).1 = true ↔ a = .sage)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["זה", "הדבר", "בפרשת", "נדרים"] ∧
     (words.drop 17).take 4 = ["זה", "הדבר", "בשחוטי", "חוץ"] ∧
     (words.drop 24).take 7 = ["על", "השחיטה", "חייב", "ואין", "חייב", "על", "המליקה"]) ∧
    (paragraph6.take 2 = paragraph7.take 2 ∧ paragraph7.drop 10 = ["ואין","חייב","על","המליקה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoExclusiveReadingsOfThisThing

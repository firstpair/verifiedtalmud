import VerifiedTalmud.Catalog
/-! 8a:1–2. The negation modifying ordered study in the diagnosis disappears in the concluding comparison. Distinguish the practical answer from its scriptural support and from the final stronger comparison. -/
namespace Talmud.DisorderedReviewAndTimeInStudy
open Catalog

def paragraph1 : List String := ["שלמודו", "קשה", "עליו", "כברזל", "בשביל", "משנתו", "שאינה", "סדורה", "עליו", "שנאמר", "(קהלת", "י,", "י)", "והוא", "לא", "פנים", "קלקל"]
def paragraph2 : List String := ["מאי", "תקנתיה", "ירבה", "בישיבה", "שנאמר", "(קהלת", "י,", "י)", "וחילים", "יגבר", "ויתרון", "הכשיר", "חכמה", "כ\"ש", "אם", "משנתו", "סדורה", "לו", "מעיקרא"]

def words : List String := paragraph1 ++ paragraph2
abbrev review66 (p : List String) := (p.drop (p.idxOf "משנתו" + 1)).take 2

theorem textualCase  :
    ((words.drop 5).take 4 = ["משנתו", "שאינה", "סדורה", "עליו"] ∧
     (words.drop 31).take 5 = ["אם", "משנתו", "סדורה", "לו", "מעיקרא"]) ∧
    (review66 paragraph1 = ["שאינה","סדורה"] ∧ review66 paragraph2 = ["סדורה","לו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["מאי", "תקנתיה", "ירבה", "בישיבה"] ∧
     (words.drop 25).take 2 = ["וחילים", "יגבר"] ∧
     (words.drop 27).take 3 = ["ויתרון", "הכשיר", "חכמה"]) ∧
    (paragraph2.idxOf "בישיבה" < paragraph2.idxOf "וחילים" ∧ paragraph2.idxOf "וחילים" < paragraph2.idxOf "ויתרון" ∧ paragraph2.idxOf "ויתרון" < paragraph2.idxOf "מעיקרא" ∧ paragraph2.getLast? = some "מעיקרא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisorderedReviewAndTimeInStudy

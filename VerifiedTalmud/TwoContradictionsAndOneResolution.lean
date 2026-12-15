import VerifiedTalmud.Catalog
/-! 46a:2–3. Each conflict is introduced independently by the same marker. Distinguish the negated marker in the lulav answer from the final unqualified difficulty about sukkah. -/
namespace Talmud.TwoContradictionsAndOneResolution
open Catalog

def paragraph2 : List String := ["קשיא", "לולב", "אלולב", "קשיא", "סוכה", "אסוכה"]
def paragraph3 : List String := ["בשלמא", "לולב", "אלולב", "לא", "קשיא", "כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים", "אלא", "סוכה", "סוכה", "קשיא"]

def words : List String := paragraph2 ++ paragraph3


theorem textualCase  :
    ((words.drop 0).take 6 = ["קשיא", "לולב", "אלולב", "קשיא", "סוכה", "אסוכה"]) ∧
    (paragraph2.count "קשיא" = 2 ∧ paragraph2.idxOf "לולב" < paragraph2.idxOf "סוכה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 15 = ["לולב", "אלולב", "לא", "קשיא", "כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"] ∧
     (words.drop 22).take 4 = ["אלא", "סוכה", "סוכה", "קשיא"]) ∧
    ((paragraph3.drop (paragraph3.idxOf "אלולב" + 1)).take 2 = ["לא","קשיא"] ∧ paragraph3.drop (paragraph3.idxOf "אלא") = ["אלא","סוכה","סוכה","קשיא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoContradictionsAndOneResolution

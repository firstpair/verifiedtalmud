import VerifiedTalmud.Catalog
/-! 57a:2–3. Track the proposed extension of two placements reaching four sides. Count the burnt and sin offerings as independent texts teaching the same requirement. The absence of this obstacle does not by itself establish an analogy. -/
namespace Talmud.SurroundingTheAltarInTwoTexts
open Catalog

def paragraph2 : List String := ["אי", "מה", "להלן", "שתי", "מתנות", "שהן", "ארבע", "אף", "כאן", "שתי", "מתנות", "שהן", "ארבע"]
def paragraph3 : List String := ["אמר", "אביי", "למה", "לי", "למכתב", "(ויקרא", "א,", "ה)", "סביב", "בעולה", "סביב", "בחטאת", "הוו", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]

def words : List String := paragraph2 ++ paragraph3
abbrev blocked (burnt sinOffering : Bool) := burnt && sinOffering

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["אף", "כאן", "שתי", "מתנות", "שהן", "ארבע"] ∧
     (words.drop 13).take 2 = ["אמר", "אביי"] ∧
     (words.drop 21).take 9 = ["סביב", "בעולה", "סביב", "בחטאת", "הוו", "שני", "כתובין", "הבאין", "כאחד"]) ∧
    (blocked true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 30).take 7 = ["וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (blocked b s = false ↔ b = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.SurroundingTheAltarInTwoTexts

import VerifiedTalmud.Catalog
/-! 3b:1–2. Compare Rabbi Meir’s signature test with the contrasting writing test in the opening alternatives. The subsequent rabbinic qualification is a separate question. Within this comparison alone, both requirements are met exactly when both stages have the stated purpose. -/
namespace Talmud.MeirWritingSigningPurpose
open Catalog

def paragraph1 : List String := ["חתימה", "לשמה", "אי", "רבי", "מאיר", "חתימה", "בעי", "כתיבה", "לא", "בעי", "דתנן", "אין", "כותבין", "במחובר", "לקרקע", "כתבו", "על", "המחובר", "לקרקע", "תלשו", "חתמו", "ונתנו", "לה", "כשר"]
def paragraph2 : List String := ["אי", "רבי", "אלעזר", "כתיבה", "בעי", "חתימה", "לא", "בעי", "וכי", "תימא", "לעולם", "רבי", "אלעזר", "היא", "וכי", "לא", "בעי", "רבי", "אלעזר", "חתימה", "לשמה", "מדאורייתא", "מדרבנן", "בעי", "והא", "שלשה", "גיטין", "פסולין", "דרבנן", "ולא", "בעי", "רבי", "אלעזר", "חתימה", "לשמה"]

def words : List String := paragraph1 ++ paragraph2
def meets (p : Person) (writing signing : Bool) := if p = «rabbi-meir» then signing else writing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 8 = ["אי", "רבי", "מאיר", "חתימה", "בעי", "כתיבה", "לא", "בעי"] ∧
     (words.drop 24).take 8 = ["אי", "רבי", "אלעזר", "כתיבה", "בעי", "חתימה", "לא", "בעי"]) ∧
    (meets «rabbi-meir» w s ≠ w ↔ w ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 2 = ["חתימה", "לשמה"] ∧
     (words.drop 27).take 5 = ["כתיבה", "בעי", "חתימה", "לא", "בעי"]) ∧
    ((meets «rabbi-meir» w s && w) = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.MeirWritingSigningPurpose

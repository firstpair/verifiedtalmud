import VerifiedTalmud.Catalog
/-! 80b:5–6. Treat the two voice descriptions as textual conjunctions in Rabbi Shimon ben Elazar’s account, without inferring a medical diagnosis. Holding the shared indistinguishability condition fixed, the two conjunctions differ only if it holds and the quality flags differ. -/
namespace Talmud.ShimonVoiceCriteria
open Catalog

def paragraph5 : List String := ["ויש", "אומרים", "כל", "המטיל", "מים", "ואין", "עושה", "כיפה", "ויש", "אומרים", "כל", "ששכבת", "זרעו", "דוחה", "ויש", "אומרים", "כל", "שאין", "מימי", "רגליו", "מחמיצין", "אחרים", "אומרים", "כל", "שרוחץ", "בימות", "הגשמים", "ואין", "בשרו", "מעלה", "הבל", "רבי", "שמעון", "בן", "אלעזר", "אומר", "כל", "שקולו", "לקוי", "ואין", "ניכר", "בין", "איש", "לאשה"]
def paragraph6 : List String := ["ואיזו", "היא", "אילונית", "כל", "שהיא", "בת", "עשרים", "ולא", "הביאה", "ב'", "שערות", "ואפי'", "הביאה", "לאחר", "מכאן", "הרי", "היא", "כאילונית", "לכל", "דבריה", "ואלו", "הן", "סימניה", "כל", "שאין", "לה", "דדים", "ומתקשה", "בשעת", "תשמיש", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כל", "שאין", "לה", "שיפולי", "מעים", "כנשים", "רבי", "שמעון", "בן", "אלעזר", "אומר", "כל", "שקולה", "עבה", "ואינה", "ניכרת", "בין", "אשה", "לאיש"]

def words : List String := paragraph5 ++ paragraph6
abbrev vocalSign (quality indistinct : Bool) := quality && indistinct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 34).take 1 = ["אלעזר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 77).take 1 = ["גמליאל"]) else
  false

theorem textualCase (a b u : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 31).take 13 = ["רבי", "שמעון", "בן", "אלעזר", "אומר", "כל", "שקולו", "לקוי", "ואין", "ניכר", "בין", "איש", "לאשה"] ∧
     (words.drop 90).take 8 = ["כל", "שקולה", "עבה", "ואינה", "ניכרת", "בין", "אשה", "לאיש"]) ∧
    (vocalSign a u = true ∧ vocalSign b u = true ↔ u = true ∧ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases u <;> decide

theorem consequence (a b u : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 39).take 5 = ["ואין", "ניכר", "בין", "איש", "לאשה"] ∧
     (words.drop 93).take 5 = ["ואינה", "ניכרת", "בין", "אשה", "לאיש"]) ∧
    (vocalSign a u ≠ vocalSign b u ↔ u = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases u <;> decide

end Talmud.ShimonVoiceCriteria

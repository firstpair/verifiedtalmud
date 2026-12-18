import VerifiedTalmud.Catalog
/-! 72a:1–3. The flag says whether he deliberately uprooted the designation. The first clause uproots and the latter errs. -/
namespace Talmud.UprootingOrError
open Catalog

def paragraph1 : List String := ["במאי", "עסקינן", "אילימא", "בטועה", "שמעת", "מינה", "עקירה", "בטעות", "הויא", "עקירה", "אלא", "בעוקר"]
def paragraph2 : List String := ["אימא", "סיפא", "ושאר", "כל", "הזבחים", "ששחטן", "לשום", "הפסח", "אם", "אינן", "ראויין", "חייב", "אם", "ראויין", "הן", "ר'", "אליעזר", "מחייב", "חטאת", "ור'", "יהושע", "פוטר", "ואי", "בעוקר", "מה", "לי", "ראויין", "מה", "לי", "שאינן", "ראויין"]
def paragraph3 : List String := ["אלא", "פשיטא", "בטועה", "רישא", "בעוקר", "וסיפא", "בטועה", "א\"ר", "אבין", "אין", "רישא", "בעוקר", "וסיפא", "בטועה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fitMatters2329 (uprooting : Bool) := !uprooting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 50).take 2 = ["א\"ר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 34).take 9 = ["ואי", "בעוקר", "מה", "לי", "ראויין", "מה", "לי", "שאינן", "ראויין"]) ∧
    (fitMatters2329 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 52).take 5 = ["אין", "רישא", "בעוקר", "וסיפא", "בטועה"]) ∧
    (fitMatters2329 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootingOrError

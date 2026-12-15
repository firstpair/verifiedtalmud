import VerifiedTalmud.Catalog
/-! 7b:3–5. Use the exact seventy-one seats reported by Hiyya bar Gamda in the name of Yosei son of Hanina. For the two described audiences assume known guilt or known purity. Record discouragement before erasure and encouragement afterward. -/
namespace Talmud.CourtSizeAndTheTwoAdmonitions
open Catalog

def paragraph3 : List String := ["גמ׳", "מנהני", "מילי", "א\"ר", "חייא", "בר", "גמדא", "א\"ר", "יוסי", "בר'", "חנינא", "אתיא", "תורה", "תורה", "כתיב", "הכא", "(במדבר", "ה,", "ל)", "ועשה", "לה", "הכהן", "את", "כל", "התורה", "וכתיב", "התם", "(דברים", "יז,", "יא)", "על", "פי", "התורה", "אשר", "יורוך", "מה", "להלן", "בשבעים", "ואחד", "אף", "כאן", "בשבעים", "ואחד"]
def paragraph4 : List String := ["ומאיימין", "עליה", "וכו'", "ורמינהו", "כדרך", "שמאיימין", "עליה", "שלא", "תשתה", "כך", "מאיימין", "עליה", "שתשתה", "אומרים", "לה", "בתי", "אם", "ברור", "לך", "הדבר", "שטהורה", "את", "עמדי", "על", "בורייך", "ושתי", "לפי", "שאין", "מים", "המרים", "דומין", "אלא", "לסם", "יבש", "שמונח", "על", "בשר", "חי", "אם", "יש", "שם", "מכה", "מחלחל", "ויורד", "אין", "שם", "מכה", "אינו", "מועיל", "כלום"]
def paragraph5 : List String := ["לא", "קשיא", "כאן", "קודם", "שנמחקה", "מגילה", "כאן", "לאחר", "שנמחקה", "מגילה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev fullCourt (present missing : Nat) := present + missing = 71
abbrev counsel (erased certainPure : Bool) := (!erased && !certainPure, erased && certainPure)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 4).take 3 = ["חייא", "בר", "גמדא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 8).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (n k : Nat) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 11).take 3 = ["אתיא", "תורה", "תורה"] ∧
     (words.drop 35).take 8 = ["מה", "להלן", "בשבעים", "ואחד", "אף", "כאן", "בשבעים", "ואחד"]) ∧
    (n ≤ 71 → (fullCourt n k ↔ k = 71-n)) := by
  refine ⟨by decide, ?_⟩
  unfold fullCourt
  omega

theorem consequence (e p : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 59).take 10 = ["אם", "ברור", "לך", "הדבר", "שטהורה", "את", "עמדי", "על", "בורייך", "ושתי"] ∧
     (words.drop 95).take 8 = ["כאן", "קודם", "שנמחקה", "מגילה", "כאן", "לאחר", "שנמחקה", "מגילה"]) ∧
    (counsel e p ≠ (true,true) ∧ (counsel e p = (false,true) ↔ e = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.CourtSizeAndTheTwoAdmonitions

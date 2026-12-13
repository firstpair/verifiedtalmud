import VerifiedTalmud.Catalog
/-! 30a:7. Count the twenty-four songs and the two successive calls to the gates as distinct appeals. On that convention the first answer belongs to Solomon’s invocation of David at position twenty-seven. In the episode the one invoking past merit and the one publicly vindicated have distinct roles. No reversal of the two names can preserve the report at any stage. -/
namespace Talmud.SolomonsAppealForDavidsSake
open Catalog

def words : List String := ["כשבנה", "שלמה", "את", "בית", "המקדש", "ביקש", "להכניס", "ארון", "לבית", "קדשי", "הקדשים", "דבקו", "שערים", "זה", "בזה", "אמר", "שלמה", "עשרים", "וארבעה", "רננות", "ולא", "נענה", "פתח", "ואמר", "(תהלים", "כד,", "ז)", "שאו", "שערים", "ראשיכם", "והנשאו", "פתחי", "עולם", "ויבא", "מלך", "הכבוד", "רהטו", "בתריה", "למיבלעיה", "אמרו", "מי", "הוא", "זה", "מלך", "הכבוד", "אמר", "להו", "ה'", "עזוז", "וגבור", "חזר", "ואמר", "(תהלים", "כד,", "ט)", "שאו", "שערים", "ראשיכם", "ושאו", "פתחי", "עולם", "ויבא", "מלך", "הכבוד", "מי", "הוא", "זה", "מלך", "הכבוד", "ה'", "צבאות", "הוא", "מלך", "הכבוד", "סלה", "ולא", "נענה", "כיון", "שאמר", "(דברי", "הימים", "ב", "ו,", "מב)", "ה'", "אלהים", "אל", "תשב", "פני", "משיחך", "זכרה", "לחסדי", "דוד", "עבדך", "מיד", "נענה", "באותה", "שעה", "נהפכו", "פני", "כל", "שונאי", "דוד", "כשולי", "קדירה", "וידעו", "כל", "העם", "וכל", "ישראל", "שמחל", "לו", "הקב\"ה", "על", "אותו", "עון", "ולא", "יפה", "אמר", "שלמה", "ושבח", "אני", "את", "המתים", "שכבר", "מתו"]

def answered (speaker invoked : Person) (stage : Nat) :=
  speaker = «king-solomon» ∧ invoked = «king-david» ∧ stage = 24 + 2 + 1

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 1).take 1 = ["שלמה"]) else
  if p = «king-david» then decide ((words.drop 92).take 1 = ["דוד"]) else
  false

theorem textualCase (p q : Person) (n : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 15).take 7 = ["אמר", "שלמה", "עשרים", "וארבעה", "רננות", "ולא", "נענה"] ∧
     (words.drop 50).take 2 = ["חזר", "ואמר"] ∧
     (words.drop 90).take 6 = ["זכרה", "לחסדי", "דוד", "עבדך", "מיד", "נענה"]) ∧
    (answered p q n → p ≠ q ∧ n > 26 ∧ n-1 = 26) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl,rfl⟩; decide

theorem consequence (p q : Person) (i j : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 105).take 11 = ["וידעו", "כל", "העם", "וכל", "ישראל", "שמחל", "לו", "הקב\"ה", "על", "אותו", "עון"] ∧
     (words.drop 116).take 10 = ["ולא", "יפה", "אמר", "שלמה", "ושבח", "אני", "את", "המתים", "שכבר", "מתו"]) ∧
    (answered p q i → ¬ answered q p j) := by
  refine ⟨by decide, ?_⟩
  intro h h2
  exact ((textualCase p q i).2 h).1 (h.1.trans h2.1.symm)

end Talmud.SolomonsAppealForDavidsSake

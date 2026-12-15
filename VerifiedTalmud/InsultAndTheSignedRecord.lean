import VerifiedTalmud.Catalog
/-! 71a:5. Rabbi Yosei describes retaliation for an oral insult. Track it separately from completing a signed record. Hold witnesses and writing materials fixed. The polemical description emphasizes both writing and signature. -/
namespace Talmud.InsultAndTheSignedRecord
open Catalog

def words : List String := ["תניא", "אמר", "ר'", "יוסי", "בא", "וראה", "סמיות", "עיניהם", "של", "מלוי", "ברבית", "אדם", "קורא", "לחבירו", "רשע", "יורד", "עמו", "לחייו", "והם", "מביאין", "עדים", "ולבלר", "וקולמוס", "ודיו", "וכותבין", "וחותמין", "פלוני", "זה", "כפר", "באלהי", "ישראל"]

abbrev resented (calledWicked : Bool) := calledWicked
abbrev recorded (written signed : Bool) := written && signed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 3 = ["אמר", "ר'", "יוסי"] ∧
     (words.drop 11).take 7 = ["אדם", "קורא", "לחבירו", "רשע", "יורד", "עמו", "לחייו"]) ∧
    (resented true = true ∧ recorded false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 6 = ["והם", "מביאין", "עדים", "ולבלר", "וקולמוס", "ודיו"] ∧
     (words.drop 24).take 7 = ["וכותבין", "וחותמין", "פלוני", "זה", "כפר", "באלהי", "ישראל"]) ∧
    (recorded w s = resented true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.InsultAndTheSignedRecord

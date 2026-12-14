import VerifiedTalmud.Catalog
/-! 9a:8–9. Count circumcision, immersion and the sprinkling of blood once each. A true flag records sprinkling. The inference rests on the stated rule that sprinkling is not done without immersion. -/
namespace Talmud.CovenantEntryRites
open Catalog

def paragraph8 : List String := ["אמר", "מר", "מה", "אבותיכם", "לא", "נכנסו", "לברית", "אלא", "כו'", "בשלמא", "מילה", "דכתיב", "(יהושע", "ה,", "ה)", "כי", "מולים", "היו", "כל", "העם", "היוצאים", "אי", "נמי", "מהכא", "(יחזקאל", "טז,", "ו)", "ואעבור", "עליך", "ואראך", "מתבוססת", "בדמיך", "ואומר", "לך", "בדמיך", "חיי", "וגו'"]
def paragraph9 : List String := ["הרצאת", "דמים", "דכתיב", "(שמות", "כד,", "ה)", "וישלח", "את", "נערי", "בני", "ישראל", "אלא", "טבילה", "מנלן", "דכתיב", "(שמות", "כד,", "ו)", "ויקח", "משה", "חצי", "הדם", "ויזרק", "על", "העם", "ואין", "הזאה", "בלא", "טבילה"]

def words : List String := paragraph8 ++ paragraph9
abbrev immersed (sprinkled : Bool) := sprinkled

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 56).take 1 = ["משה"]) else
  false

theorem textualCase (c i b : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 15).take 6 = ["כי", "מולים", "היו", "כל", "העם", "היוצאים"]) ∧
    (c = 1 → i = 1 → b = 1 → c + i + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 62).take 4 = ["ואין", "הזאה", "בלא", "טבילה"]) ∧
    (immersed s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CovenantEntryRites

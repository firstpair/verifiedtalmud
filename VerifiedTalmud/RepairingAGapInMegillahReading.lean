import VerifiedTalmud.Catalog
/-! 18b:6–8. Assume the reader supplies missing material in order. Compare a partial defect with one affecting the entire text, holding legibility fixed. Keep the correctly read prefix and discard any later out-of-order reading. A late arrival has an empty prefix. -/
namespace Talmud.RepairingAGapInMegillahReading
open Catalog

def paragraph6 : List String := ["ת\"ר", "השמיט", "בה", "סופר", "אותיות", "או", "פסוקין", "וקראן", "הקורא", "כמתורגמן", "המתרגם", "יצא"]
def paragraph7 : List String := ["מיתיבי", "היו", "בה", "אותיות", "מטושטשות", "או", "מקורעות", "אם", "רשומן", "ניכר", "כשרה", "ואם", "לאו", "פסולה", "לא", "קשיא", "הא", "בכולה", "הא", "במקצתה"]
def paragraph8 : List String := ["ת\"ר", "השמיט", "בה", "הקורא", "פסוק", "אחד", "לא", "יאמר", "אקרא", "את", "כולה", "ואח\"כ", "אקרא", "אותו", "פסוק", "אלא", "קורא", "מאותו", "פסוק", "ואילך", "נכנס", "לבית", "הכנסת", "ומצא", "צבור", "שקראו", "חציה", "לא", "יאמר", "אקרא", "חציה", "עם", "הצבור", "ואח\"כ", "אקרא", "חציה", "אלא", "קורא", "אותה", "מתחילתה", "ועד", "סופה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev usable (whole illegible : Bool) := !(whole && illegible)
abbrev reread (verses : List Nat) (gap : Nat) := verses.take gap ++ verses.drop gap

theorem textualCase (i : Bool) :
    ((words.drop 1).take 11 = ["השמיט", "בה", "סופר", "אותיות", "או", "פסוקין", "וקראן", "הקורא", "כמתורגמן", "המתרגם", "יצא"] ∧
     (words.drop 19).take 7 = ["אם", "רשומן", "ניכר", "כשרה", "ואם", "לאו", "פסולה"] ∧
     (words.drop 28).take 4 = ["הא", "בכולה", "הא", "במקצתה"]) ∧
    (usable false i ≠ usable true i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (vs : List Nat) (n : Nat) :
    ((words.drop 47).take 5 = ["אלא", "קורא", "מאותו", "פסוק", "ואילך"] ∧
     (words.drop 68).take 6 = ["אלא", "קורא", "אותה", "מתחילתה", "ועד", "סופה:"]) ∧
    (reread vs n = vs ∧ reread vs 0 = vs) := by
  refine ⟨by decide, ?_⟩
  simp [reread]

end Talmud.RepairingAGapInMegillahReading

import VerifiedTalmud.Catalog
/-! 135b:11–12. Only when the writing was meant to strengthen the recipient’s claim, as Rav Dimi reports. It is not written; the inference for a dying man is limited to strengthening. -/
namespace Talmud.WriteAndGiveAfterDeath
open Catalog

def paragraph11 : List String := ["מאי", "תיבדק", "כי", "אתא", "רב", "דימי", "אמר", "דייתיקי", "מבטלת", "דייתיקי", "שכיב", "מרע", "שאמר", "כתבו", "ותנו", "מנה", "לפלוני", "ומת", "רואין", "אם", "כמיפה", "את", "כחו", "כותבין", "ואם", "לאו", "אין", "כותבין"]
def paragraph12 : List String := ["מתיב", "ר'", "אבא", "בר", "ממל", "בריא", "שאמר", "כתבו", "ותנו", "מנה", "לפלוני", "ומת", "אין", "כותבין", "ונותנין", "הא", "שכיב", "מרע", "כותבין", "ונותנין", "הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "במיפה", "את", "כחו"]

def words : List String := paragraph11 ++ paragraph12
abbrev written (dying strengthening : Bool) := dying && strengthening

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 4).take 2 = ["רב", "דימי"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 30).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 18).take 10 = ["רואין", "אם", "כמיפה", "את", "כחו", "כותבין", "ואם", "לאו", "אין", "כותבין"]) ∧
    (written true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 33).take 10 = ["בריא", "שאמר", "כתבו", "ותנו", "מנה", "לפלוני", "ומת", "אין", "כותבין", "ונותנין"]) ∧
    (written false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WriteAndGiveAfterDeath

import VerifiedTalmud.Catalog
/-! 10a:6–7. The flags mark a day at the end of a year and Rabbi Meir’s view that one day in a year counts as a year. He counts it only at the end, not at the beginning. The flags mark part of a day and its place at the beginning of her count. For a menstruating woman part of a day counts at the beginning but not at the end; Rava argues that a year should count at least as well. -/
namespace Talmud.OneDayAtTheEndOfTheYear
open Catalog

def paragraph6 : List String := ["אפילו", "תימא", "ר\"מ", "כי", "קאמר", "ר\"מ", "יום", "אחד", "בשנה", "חשוב", "שנה", "בסוף", "שנה", "אבל", "בתחלת", "שנה", "לא"]
def paragraph7 : List String := ["אמר", "רבא", "ולאו", "ק\"ו", "הוא", "ומה", "נדה", "שאין", "תחילת", "היום", "עולה", "לה", "בסופה", "סוף", "היום", "עולה", "לה", "בתחלתה", "שנה", "שיום", "אחד", "עולה", "לה", "בסופה"]

def words : List String := paragraph6 ++ paragraph7
abbrev dayCountsAsYear (atEnd meirView : Bool) := meirView && atEnd
abbrev niddahCounts (partialDay atBeginning : Bool) := partialDay && atBeginning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["בסוף", "שנה", "אבל", "בתחלת", "שנה", "לא"]) ∧
    (dayCountsAsYear true true = true ∧ dayCountsAsYear false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["ומה", "נדה", "שאין", "תחילת", "היום", "עולה", "לה", "בסופה"]) ∧
    (niddahCounts true true = true ∧ niddahCounts p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneDayAtTheEndOfTheYear

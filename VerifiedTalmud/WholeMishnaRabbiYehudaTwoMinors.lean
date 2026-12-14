import VerifiedTalmud.Catalog
/-! 19b:10–12. The first flag says the latter clause names Rabbi Yehuda, the second that the mishna is read as speaking of two kinds of minor. Read plainly, a first clause followed by a named dissent is not Rabbi Yehuda’s. The mishna is read as incomplete: a minor who has not reached training age is unfit, one who has is fit even from the outset. The flags say the whole mishna is Rabbi Yehuda’s and that the minor has reached training age. -/
namespace Talmud.WholeMishnaRabbiYehudaTwoMinors
open Catalog

def paragraph10 : List String := ["ודלמא", "הא", "כדאיתא", "והא", "כדאיתא", "מדקתני", "סיפא", "רבי", "יהודה", "מכשיר", "בקטן", "מכלל", "דרישא", "לאו", "ר'", "יהודה", "היא"]
def paragraph11 : List String := ["ודלמא", "כולה", "ר'", "יהודה", "היא", "מי", "דמי", "רישא", "לפסולה", "וסיפא", "לכשירה"]
def paragraph12 : List String := ["ודלמא", "כולה", "ר'", "יהודה", "היא", "ותרי", "גווני", "קטן", "קתני", "לה", "וחסורי", "מיחסרא", "והכי", "קתני", "הכל", "כשרין", "לקרות", "את", "המגילה", "חוץ", "מחרש", "שוטה", "וקטן", "בד\"א", "בקטן", "שלא", "הגיע", "לחינוך", "אבל", "בקטן", "שהגיע", "לחינוך", "אפילו", "לכתחלה", "שר'", "יהודה", "מכשיר", "בקטן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev firstClauseYehuda (latterNamesYehuda twoKindsOfMinor : Bool) : Bool := !latterNamesYehuda || twoKindsOfMinor
abbrev minorFit (wholeIsYehuda reachedEducation : Bool) : Bool := wholeIsYehuda && reachedEducation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 5 = ["מדקתני", "סיפא", "רבי", "יהודה", "מכשיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["מכלל", "דרישא", "לאו", "ר'", "יהודה", "היא"]) ∧
    (firstClauseYehuda true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 56).take 6 = ["אבל", "בקטן", "שהגיע", "לחינוך", "אפילו", "לכתחלה"]) ∧
    (firstClauseYehuda true true = true ∧ minorFit true e = e ∧ minorFit false true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WholeMishnaRabbiYehudaTwoMinors

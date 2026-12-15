import VerifiedTalmud.Catalog
/-! 3a:11–12. The flags mark a concern that the bill be written for her sake and a concern that it be confused with ratifying ordinary documents. Rabba: if the declaration were only about ratification, “signed before me” would do; “written before me” shows the concern for her sake. With the same flags: for Rava there is no concern for her sake, but without “written” people would confuse it with ratifying ordinary documents by one witness. With neither concern the clause would be unnecessary. -/
namespace Talmud.WrittenBeforeMeForLishmaOrConfusion
open Catalog

def paragraph11 : List String := ["ורבה", "מ\"ט", "לא", "אמר", "כרבא", "אמר", "לך", "א\"כ", "ניתני", "בפני", "נחתם", "ותו", "לא", "בפני", "נכתב", "ל\"ל", "ש\"מ", "בעינן", "לשמה"]
def paragraph12 : List String := ["ורבא", "בדין", "הוא", "דליתני", "הכי", "אלא", "דא\"כ", "אתי", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "בעד", "אחד"]

def words : List String := paragraph11 ++ paragraph12
abbrev saysWritten (lishmaConcern confusionConcern : Bool) := lishmaConcern || confusionConcern

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["ורבה"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["כרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 3 = ["ש\"מ", "בעינן", "לשמה"]) ∧
    (saysWritten true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 9 = ["אלא", "דא\"כ", "אתי", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "בעד", "אחד"]) ∧
    (saysWritten false true = true ∧ saysWritten false false = false ∧ saysWritten l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WrittenBeforeMeForLishmaOrConfusion

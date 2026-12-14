import VerifiedTalmud.Catalog
/-! 13b:4–5. Had only the case with a flawed majority been taught, one might say he concedes where the majority is fit. So both cases had to be taught. When witnesses testify that she was taken captive. -/
namespace Talmud.CaptiveWhoSaysSheIsPure
open Catalog

def paragraph4 : List String := ["ואי", "אשמעינן", "בההיא", "בההיא", "קאמר", "רבי", "יהושע", "אבל", "בהא", "אימא", "מודה", "לר\"ג", "צריכא"]
def paragraph5 : List String := ["מיתיבי", "זו", "עדות", "שהאשה", "כשרה", "לה", "ורבי", "יהושע", "אומר", "אינה", "נאמנת", "אמר", "להם", "ר\"י", "אי", "אתם", "מודים", "בשבויה", "שנשבית", "ויש", "לה", "עדים", "שנשבית", "והיא", "אומרת", "טהורה", "אני", "שאינה", "נאמנת"]

def words : List String := paragraph4 ++ paragraph5
abbrev mightConcede (onlyOneCaseTaught majorityFitHere : Bool) := onlyOneCaseTaught && majorityFitHere
abbrev credible (witnessesToCapture saysPure : Bool) := saysPure && !witnessesToCapture

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 3).take 4 = ["בההיא", "קאמר", "רבי", "יהושע"]) else
  false

theorem textualCase (t m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 8 = ["בההיא", "קאמר", "רבי", "יהושע", "אבל", "בהא", "אימא", "מודה"]) ∧
    (mightConcede t m = true ↔ t = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 10 = ["ויש", "לה", "עדים", "שנשבית", "והיא", "אומרת", "טהורה", "אני", "שאינה", "נאמנת"]) ∧
    (credible w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CaptiveWhoSaysSheIsPure

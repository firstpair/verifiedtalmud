import VerifiedTalmud.Catalog
/-! 52a:6–7. The flags mark that the lit wick was poured into his mouth and that he died first by the strangling cloth. The mishna sinks him in dung, pulls the cloth until he opens his mouth and pours in the wick. Same flags. Rabbi Yehuda: if he died at their hands the mitzva of burning was not fulfilled, so he opens the mouth with tongs instead. -/
namespace Talmud.WickOfLeadAndRabbiYehuda
open Catalog

def paragraph6 : List String := ["מתני׳", "מצות", "הנשרפין", "היו", "משקעין", "אותו", "בזבל", "עד", "ארכובותיו", "ונותנין", "סודר", "קשה", "לתוך", "הרכה", "וכורך", "על", "צוארו", "זה", "מושך", "אצלו", "וזה", "מושך", "אצלו", "עד", "שפותח", "את", "פיו", "ומדליק", "את", "הפתילה", "וזורקה", "לתוך", "פיו", "ויורדת", "לתוך", "מעיו", "וחומרת", "את", "בני", "מעיו"]
def paragraph7 : List String := ["ר'", "יהודה", "אומר", "אף", "הוא", "אם", "מת", "בידם", "לא", "היו", "מקיימין", "בו", "מצות", "שריפה", "אלא", "פותח", "את", "פיו", "בצבת", "שלא", "בטובתו", "ומדליק", "את", "הפתילה", "וזורקה", "לתוך", "פיו", "ויורדת", "לתוך", "מעיו", "וחומרת", "את", "בני", "מעיו"]

def words : List String := paragraph6 ++ paragraph7
abbrev burningDone (wickPoured diedFirst : Bool) : Bool := wickPoured && !diedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (w d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["היו", "משקעין", "אותו", "בזבל", "עד", "ארכובותיו"]) ∧
    (burningDone w d = true ↔ w = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 9 = ["אם", "מת", "בידם", "לא", "היו", "מקיימין", "בו", "מצות", "שריפה"]) ∧
    (burningDone w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WickOfLeadAndRabbiYehuda

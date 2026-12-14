import VerifiedTalmud.Catalog
/-! 84a:13–14. The first flag marks a positive command that follows the prohibition. Rabbi Yaakov looks only at whether the prohibition involves an action. He is not modeled as a person here. -/
namespace Talmud.LeftoverPaschalNoLashes
open Catalog

def paragraph13 : List String := ["גמ׳", "בשלמא", "מותיר", "בטהור", "דתניא", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "והנותר", "ממנו", "עד", "בקר", "וגו'", "בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקה", "דברי", "רבי", "יהודה"]
def paragraph14 : List String := ["רבי", "יעקב", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דהוה", "ליה", "לאו", "שאין", "בו", "מעשה", "ואין", "לוקין", "עליו", "אלא", "שובר", "בטמא", "מנלן", "דאמר", "קרא", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "בו", "בכשר", "ולא", "בפסול"]

def words : List String := paragraph13 ++ paragraph14
abbrev lashes (positiveFollows hasAction : Bool) := !positiveFollows && hasAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 1 = ["יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 8 = ["ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקה"]) ∧
    (lashes true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 7 = ["לאו", "שאין", "בו", "מעשה", "ואין", "לוקין", "עליו"]) ∧
    (lashes false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LeftoverPaschalNoLashes

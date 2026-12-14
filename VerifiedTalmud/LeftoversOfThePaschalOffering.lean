import VerifiedTalmud.Catalog
/-! 4b:3–4. The first flag marks a prohibition violated by an act, the second a positive command that remedies it. For Rabbi Yehuda the remedy of burning removes the flogging. Rabbi Akiva says the prohibition involves no act, and there is no flogging for a prohibition without an act. -/
namespace Talmud.LeftoversOfThePaschalOffering
open Catalog

def paragraph3 : List String := ["איכא", "דמתני", "להא", "דעולא", "אהא", "דתניא", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "והנותר", "ממנו", "עד", "בקר", "וגו'", "בא", "הכתוב", "ליתן", "עשה", "אחר", "ל\"ת", "לומר", "שאין", "לוקין", "עליו", "דברי", "ר'", "יהודה"]
def paragraph4 : List String := ["ר'", "עקיבא", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דה\"ל", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו", "מכלל", "דר'", "יהודה", "סבר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו", "מנא", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev lashes (involvesAct remediedByPositive : Bool) : Bool := involvesAct && !remediedByPositive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 4 = ["לומר", "שאין", "לוקין", "עליו"]) ∧
    (lashes a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 47).take 8 = ["וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (lashes false r = false ∧ lashes true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LeftoversOfThePaschalOffering

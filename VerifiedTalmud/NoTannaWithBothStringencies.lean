import VerifiedTalmud.Catalog
/-! 82a:1–3. The first flag says the lender is owed by the borrower, the second that the borrower is owed by a third party. Then the money is taken from the third party and given to the lender. No tanna is stringent in both respects regarding a marriage contract: one follows either Rabbi Meir on movable property or Rabbi Natan. A tanna holding both would be needed; Rava then understands Abaye’s remark that this is not a mishna. -/
namespace Talmud.NoTannaWithBothStringencies
open Catalog

def paragraph1 : List String := ["דלמא", "רבי", "נתן", "היא", "דתניא", "ר'", "נתן", "אומר", "מנין", "לנושה", "בחבירו", "מנה", "וחבירו", "בחבירו", "מנין", "שמוציאין", "מזה", "ונותנין", "לזה", "ת\"ל", "(במדבר", "ה,", "ז)", "ונתן", "לאשר", "אשם", "לו"]
def paragraph2 : List String := ["אלא", "לא", "אשכחן", "תנא", "דמחמיר", "תרי", "חומרי", "בכתובה", "אלא", "אי", "כרבי", "מאיר", "אי", "כר'", "נתן"]
def paragraph3 : List String := ["אמר", "רבא", "א\"כ", "היינו", "דשמענא", "ליה", "לאביי", "דאמר", "זו", "אינה", "משנה", "ולא", "ידענא", "מאי", "היא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev collectsFromThird (creditorOwed debtorOwed : Bool) : Bool := creditorOwed && debtorOwed
abbrev holdsBoth (followsMeir followsNatan : Bool) : Bool := followsMeir && followsNatan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 4 = ["דתניא", "ר'", "נתן", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 36).take 3 = ["אי", "כרבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 42).take 3 = ["אמר", "רבא", "א\"כ"]) else
  if p = «abaye» then decide ((words.drop 47).take 2 = ["ליה", "לאביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 4 = ["שמוציאין", "מזה", "ונותנין", "לזה"]) ∧
    (collectsFromThird true true = true ∧ collectsFromThird c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 35).take 7 = ["אלא", "אי", "כרבי", "מאיר", "אי", "כר'", "נתן"]) ∧
    (holdsBoth true false = false ∧ holdsBoth m false = false ∧ holdsBoth false n = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

end Talmud.NoTannaWithBothStringencies

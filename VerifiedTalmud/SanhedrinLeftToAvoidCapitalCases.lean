import VerifiedTalmud.Catalog
/-! 8b:16–18. The flags mark that murderers were many and that the court could not judge them all. Seeing both, the Sanhedrin moved away so as not to judge capital cases. The flags mark that the court sits in the Chamber of Hewn Stone and that it is the Sanhedrin. “From that place” teaches that the place is a condition. -/
namespace Talmud.SanhedrinLeftToAvoidCapitalCases
open Catalog

def paragraph16 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לא", "תימא", "דיני", "קנסות", "אלא", "שלא", "דנו", "דיני", "נפשות"]
def paragraph17 : List String := ["מ\"ט", "כיון", "דחזו", "דנפישי", "להו", "רוצחין", "ולא", "יכלי", "למידן", "אמרו", "מוטב", "נגלי", "ממקום", "למקום", "כי", "היכי", "דלא", "ליחייבו"]
def paragraph18 : List String := ["דכתיב", "(דברים", "יז,", "י)", "ועשית", "על", "פי", "הדבר", "אשר", "יגידו", "לך", "מן", "המקום", "ההוא", "מלמד", "שהמקום", "גורם:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev stoppedCapitalCases (manyMurderers couldNotJudge : Bool) : Bool := manyMurderers && couldNotJudge
abbrev mayJudgeCapital (inChamber sanhedrinSits : Bool) : Bool := inChamber && sanhedrinSits

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 9 = ["לא", "תימא", "דיני", "קנסות", "אלא", "שלא", "דנו", "דיני", "נפשות"]) ∧
    (stoppedCapitalCases m c = true ↔ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (i s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 46).take 2 = ["מלמד", "שהמקום"]) ∧
    (mayJudgeCapital i s = true ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

end Talmud.SanhedrinLeftToAvoidCapitalCases

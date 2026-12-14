import VerifiedTalmud.Catalog
/-! 29b:6–7. The flags mark an improper intention and the offering being left to the third day. The offering is disqualified by the intention, not by the delay itself. The flags mark an intention about time and one about place. Intentions exclude each other: the offering is piggul only when the time intention is not mixed with another. -/
namespace Talmud.IntentionsThatExcludeEachOther
open Catalog

def paragraph6 : List String := ["אחרים", "אומרים", "במחשבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי", "ורבי", "אליעזר", "לא", "יחשב", "מאי", "עביד", "ליה"]
def paragraph7 : List String := ["מיבעי", "ליה", "לכדרבי", "ינאי", "דאמר", "רבי", "ינאי", "מנין", "למחשבות", "שמוציאות", "זו", "מזו", "שנאמר", "לא", "יחשב", "לא", "יערב", "בו", "מחשבות", "אחרות"]

def words : List String := paragraph6 ++ paragraph7
abbrev disqualified (intention onThirdDay : Bool) : Bool := intention
abbrev piggul (timeIntent placeIntent : Bool) : Bool := timeIntent && !placeIntent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["ורבי", "אליעזר"]) else
  if p = «rabbi-yannai» then decide ((words.drop 19).take 3 = ["דאמר", "רבי", "ינאי"]) else
  false

theorem textualCase (i t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 6 = ["במחשבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי"]) ∧
    (disqualified i t = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 5 = ["לא", "יערב", "בו", "מחשבות", "אחרות"]) ∧
    (piggul true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IntentionsThatExcludeEachOther

import VerifiedTalmud.Catalog
/-! 5b:6–8. The first flag marks a prohibition made by a counted vote, the second a later vote annulling it. Even a rabbinic prohibition made by vote needs another vote to permit it. The flags are as before. Abaye explains that the egg was never prohibited by a vote: it depended on the testimony, and when Rabban Yoḥanan ben Zakkai’s court permitted the testimony the egg was permitted with it. -/
namespace Talmud.EggFollowsTheTestimony
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "הני", "מילי", "בדאורייתא", "אבל", "בדרבנן", "לא", "ת\"ש", "כרם", "רבעי", "והא", "כרם", "רבעי", "דרבנן", "וקאמרי", "ליה", "כבר", "נמנו", "עליך", "חבריך", "והתירוהו"]
def paragraph7 : List String := ["וכי", "תימא", "ביצה", "נמי", "אמנו", "עלה", "רבן", "יוחנן", "בן", "זכאי", "ושריוה", "כי", "אמנו", "אעדות", "אביצה", "לא", "אמנו"]
def paragraph8 : List String := ["א\"ל", "אביי", "אטו", "ביצה", "במנין", "מי", "הואי", "ביצה", "בעדות", "תליא", "מלתא", "אתסר", "עדות", "אתסר", "ביצה", "אשתרי", "עדות", "אשתרי", "ביצה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev permittedWithoutNewVote (prohibitedByVote anotherVoteHeld : Bool) : Bool := !prohibitedByVote || anotherVoteHeld

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 28).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «abaye» then decide ((words.drop 39).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["כבר", "נמנו", "עליך", "חבריך", "והתירוהו"]) ∧
    (permittedWithoutNewVote true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 4 = ["ביצה", "בעדות", "תליא", "מלתא"]) ∧
    (permittedWithoutNewVote false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.EggFollowsTheTestimony

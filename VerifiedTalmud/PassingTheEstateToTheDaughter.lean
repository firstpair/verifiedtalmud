import VerifiedTalmud.Catalog
/-! 109b:1–2. Assume no son or descendants through a son and a surviving father. Compare only the father and daughter in the objection. Assume one use per term in this explanation. Deriving the first priority from passing leaves the kinship term for spousal inheritance. -/
namespace Talmud.PassingTheEstateToTheDaughter
open Catalog

def paragraph1 : List String := ["ואי", "אתה", "מעביר", "נחלה", "מן", "האב", "אפילו", "במקום", "בת", "אם", "כן", "לא", "נכתוב", "רחמנא", "והעברתם"]
def paragraph2 : List String := ["ולמאן", "דנפקא", "ליה", "מוהעברתם", "האי", "שארו", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "שארו", "זו", "אשתו", "מלמד", "שהבעל", "יורש", "את", "אשתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev fatherTakes (prior daughter : Bool) := prior || !daughter
inductive Term where | passing | kin deriving DecidableEq
open Term
abbrev allocation (firstUse : Term) := [firstUse,kin]

theorem textualCase (d : Bool) :
    ((words.drop 0).take 9 = ["ואי", "אתה", "מעביר", "נחלה", "מן", "האב", "אפילו", "במקום", "בת"] ∧
     (words.drop 9).take 6 = ["אם", "כן", "לא", "נכתוב", "רחמנא", "והעברתם"]) ∧
    (fatherTakes true d ≠ fatherTakes false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Term) :
    ((words.drop 15).take 4 = ["ולמאן", "דנפקא", "ליה", "מוהעברתם"] ∧
     (words.drop 27).take 8 = ["שארו", "זו", "אשתו", "מלמד", "שהבעל", "יורש", "את", "אשתו"]) ∧
    ((allocation t).Nodup ↔ t = passing) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PassingTheEstateToTheDaughter

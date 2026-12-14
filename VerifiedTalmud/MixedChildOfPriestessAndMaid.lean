import VerifiedTalmud.Catalog
/-! 42b:15–16. One portion between them; unmixed they would take two. Were Elijah to say which is the slave, he is the priest’s property bought with money, who eats teruma; the flags mark the priest’s child and acquisition by money. -/
namespace Talmud.MixedChildOfPriestessAndMaid
open Catalog

def paragraph15 : List String := ["ת\"ש", "דאמר", "רב", "משרשיא", "כהנת", "שנתערב", "ולדה", "בולד", "שפחתה", "הרי", "אלו", "אוכלין", "בתרומה", "וחולקין", "חלק", "אחד", "על", "הגורן", "הגדילו", "התערובות", "משחררין", "זה", "את", "זה"]
def paragraph16 : List String := ["הכי", "השתא", "התם", "אם", "יבא", "אליהו", "ויאמר", "בחד", "מינייהו", "דעבד", "הוא", "קנין", "כספו", "קרינא", "ביה", "הכא", "לאו", "קנין", "כספו", "הוא", "כלל"]

def words : List String := paragraph15 ++ paragraph16
abbrev portions (mixed : Bool) : Nat := if mixed then 1 else 2
abbrev mayEatTeruma (priestsChild acquiredByMoney : Bool) := priestsChild || acquiredByMoney

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 3).take 2 = ["משרשיא", "כהנת"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 13).take 5 = ["וחולקין", "חלק", "אחד", "על", "הגורן"]) ∧
    (portions true = 1 ∧ portions false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 35).take 4 = ["קנין", "כספו", "קרינא", "ביה"]) ∧
    (mayEatTeruma c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MixedChildOfPriestessAndMaid

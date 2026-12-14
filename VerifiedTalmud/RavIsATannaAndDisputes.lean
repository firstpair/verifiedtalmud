import VerifiedTalmud.Catalog
/-! 83b:2–3. Penalty 1 is lashes and penalty 2 is death at the hand of Heaven. Rav holds that “I am the Lord who sanctifies them” interrupts the passage. Rav Kahana, who objects with Rav Asi, is not linked. The first flag marks the standing of a tanna, which lets him disagree with a baraita. -/
namespace Talmud.RavIsATannaAndDisputes
open Catalog

def paragraph2 : List String := ["וזר", "שאכל", "את", "התרומה:", "אמר", "רב", "זר", "שאכל", "את", "התרומה", "לוקה", "אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "לימא", "מר", "במיתה", "דכתיב", "(ויקרא", "כב,", "י)", "וכל", "זר", "לא", "יאכל", "קדש"]
def paragraph3 : List String := ["אני", "ה'", "מקדשם", "הפסיק", "הענין", "מיתיבי", "ואלו", "הן", "שבמיתה", "זר", "האוכל", "את", "התרומה", "מתניתא", "אדרב", "קא", "רמית", "רב", "תנא", "הוא", "ופליג:"]

def words : List String := paragraph2 ++ paragraph3
abbrev penalty (juxtaposedToDeath sectionInterrupted : Bool) : Nat := if juxtaposedToDeath && !sectionInterrupted then 2 else 1
abbrev mayDisagree (isTanna baraitaAgainst : Bool) := isTanna || !baraitaAgainst

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "זר"]) else
  if p = «rav-assi» then decide ((words.drop 15).take 3 = ["ורב", "אסי", "לרב"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 6).take 5 = ["זר", "שאכל", "את", "התרומה", "לוקה"]) ∧
    (penalty true i = 1 ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 47).take 4 = ["רב", "תנא", "הוא", "ופליג:"]) ∧
    (mayDisagree t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RavIsATannaAndDisputes

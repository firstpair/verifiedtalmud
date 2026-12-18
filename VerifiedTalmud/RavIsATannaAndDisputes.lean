import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83b:2–3. One denotes lashes, two death at the hand of Heaven. Rav Kahana and Rav Asi object. Rav replies that the sanctification clause interrupts the passage. The first flag marks the standing of a tanna, which lets him disagree with a baraita. -/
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
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 13).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav» = true ∧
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

import VerifiedTalmud.Catalog
/-! 52b:5. Whatever the answer to the dilemma, a skull crushed in the majority of both its height and its circumference is a tereifa. The first flag is a majority of the height; the second of the circumference. Whether the majority is of the height or of the circumference; the question stands unresolved, so a crush in one measure only is not settled as tereifa. -/
namespace Talmud.SkullCrushedInItsMajority
open Catalog

def words : List String := ["וגולגולת", "שנחבסה", "ברובה:", "בעי", "רבי", "ירמיה", "רוב", "גובהה", "או", "רוב", "היקיפה", "תיקו:"]

abbrev surelyTereifa (heightMajority circumferenceMajority : Bool) := heightMajority && circumferenceMajority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 3 = ["בעי", "רבי", "ירמיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 2 = ["וגולגולת", "שנחבסה"]) ∧
    (surelyTereifa true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 8 = ["בעי", "רבי", "ירמיה", "רוב", "גובהה", "או", "רוב", "היקיפה"]) ∧
    (surelyTereifa h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SkullCrushedInItsMajority

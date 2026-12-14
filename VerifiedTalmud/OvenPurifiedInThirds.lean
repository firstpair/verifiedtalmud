import VerifiedTalmud.Catalog
/-! 123b:20. The oven is broken into three parts. The first flag marks dividing the oven into three, the second scraping off the plaster. -/
namespace Talmud.OvenPurifiedInThirds
open Catalog

def words : List String := ["מתיב", "רבי", "ירמיה", "תנור", "שנטמא", "כיצד", "מטהרין", "אותו", "חולקו", "לשלשה", "וגורר", "את", "הטפילה"]

abbrev parts : Nat := 3
abbrev purified (divided scraped : Bool) := divided && scraped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 8).take 2 = ["חולקו", "לשלשה"]) ∧
    (p = parts → p = 3) := by
  refine ⟨by decide, ?_⟩
  unfold parts
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 3 = ["וגורר", "את", "הטפילה"]) ∧
    (purified true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OvenPurifiedInThirds

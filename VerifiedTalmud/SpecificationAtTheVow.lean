import VerifiedTalmud.Catalog
/-! 102b:21. Abaye’s qualification continues on 103a. If the vow named the type, changing it fails to discharge the obligation. For a general vow the later designation does not bind the person to that type for this test. -/
namespace Talmud.SpecificationAtTheVow
open Catalog

def words : List String := ["ואמר", "אביי", "לא", "שנו"]

abbrev satisfies152 (specifiedAtVow changed : Bool) := !(specifiedAtVow && changed)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["ואמר", "אביי", "לא", "שנו"]) ∧
    (satisfies152 true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["ואמר", "אביי", "לא", "שנו"]) ∧
    (satisfies152 false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SpecificationAtTheVow

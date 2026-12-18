import VerifiedTalmud.Catalog
/-! 30b:1. The flag says whether the act was with an animal. The verse would otherwise not need to list “a dog” separately. -/
namespace Talmud.NoProstitutionWithAnimals
open Catalog

def words : List String := ["מנא", "הא", "מילתא", "דאמור", "רבנן", "אין", "זנות", "לבהמות", "א\"ל", "לא", "נישמוט", "קרא", "לכתוב", "אתנן", "זונה", "וכלב"]

abbrev prostitute2581 (withAnimal : Bool) : Bool := !withAnimal

theorem textualCase  :
    ((words.drop 0).take 8 = ["מנא", "הא", "מילתא", "דאמור", "רבנן", "אין", "זנות", "לבהמות"]) ∧
    (prostitute2581 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["לא", "נישמוט", "קרא", "לכתוב", "אתנן", "זונה", "וכלב"]) ∧
    (prostitute2581 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoProstitutionWithAnimals

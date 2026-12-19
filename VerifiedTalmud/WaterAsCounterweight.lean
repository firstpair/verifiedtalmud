import VerifiedTalmud.Catalog
/-! 53a:21. The answer reads Rava as speaking of weighing against the purification water. Using the water itself for the work is distinguished from comparing a weight against it. Only the two forms of weighing are considered. The continuation is 53b:1. -/
namespace Talmud.WaterAsCounterweight
open Catalog

def words : List String := ["והאמר", "רבא", "מי", "חטאת"]

def context53bp1 : List String := ["ששקל", "בהן", "משקלות", "כשרה", "לא", "קשיא", "הא", "בגופן", "הא", "בכנגדן"]
def waterFit (usedDirectly : Bool) : Bool := !usedDirectly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["והאמר", "רבא", "מי", "חטאת"]) ∧
    ((context53bp1.drop 0).take 10 = ["ששקל", "בהן", "משקלות", "כשרה", "לא", "קשיא", "הא", "בגופן", "הא", "בכנגדן"] ∧ (waterFit false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (usedDirectly : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["והאמר", "רבא", "מי", "חטאת"]) ∧
    ((context53bp1.drop 0).take 10 = ["ששקל", "בהן", "משקלות", "כשרה", "לא", "קשיא", "הא", "בגופן", "הא", "בכנגדן"] ∧ (waterFit usedDirectly = false ↔ usedDirectly = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases usedDirectly <;> decide

end Talmud.WaterAsCounterweight

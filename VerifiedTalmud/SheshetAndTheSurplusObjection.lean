import VerifiedTalmud.Catalog
/-! 5b:9–10. In the suggested analogy both surplus offerings can be brought. The reply requires a further exclusion to block the analogy for one of them. Comparing the rule before and after the textual exclusion isolates exactly the cases meeting the surplus criterion. -/
namespace Talmud.SheshetAndTheSurplusObjection
open Catalog

def paragraph9 : List String := ["אמר", "להו", "רב", "ששת", "אשם", "למאי", "קרב", "למותרו", "חטאת", "נמי", "מיקרב", "קרבה", "מותרה"]
def paragraph10 : List String := ["חטאת", "אף", "ע\"ג", "דקרבה", "מותרה", "מיעט", "רחמנא", "הוא"]

def words : List String := paragraph9 ++ paragraph10
def eligible (surplus excluded : Bool) := surplus && !excluded

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 4 = ["אשם", "למאי", "קרב", "למותרו"] ∧
     (words.drop 8).take 5 = ["חטאת", "נמי", "מיקרב", "קרבה", "מותרה"] ∧
     (words.drop 18).take 3 = ["מיעט", "רחמנא", "הוא"]) ∧
    (eligible true a ≠ eligible true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 5 = ["חטאת", "אף", "ע\"ג", "דקרבה", "מותרה"] ∧
     (words.drop 18).take 3 = ["מיעט", "רחמנא", "הוא"]) ∧
    (eligible s false ≠ eligible s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SheshetAndTheSurplusObjection

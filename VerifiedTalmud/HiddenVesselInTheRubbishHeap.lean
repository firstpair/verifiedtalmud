import VerifiedTalmud.Catalog
/-! 25b:9–10. The first flag marks a covered vessel, the second a small item such as a knife or skewer. An uncovered vessel is taken and announced. The flags mark a covered vessel and a knife or skewer. Covered cups and bowls are left; covered knives and skewers are taken and announced. -/
namespace Talmud.HiddenVesselInTheRubbishHeap
open Catalog

def paragraph9 : List String := ["מצא", "כלי", "באשפה", "מכוסה", "לא", "יגע", "בו", "מגולה", "נוטל", "ומכריז:", "ורמינהו", "מצא", "כלי", "טמון", "באשפה", "נוטל", "ומכריז", "שכן", "דרך", "אשפה", "לפנות"]
def paragraph10 : List String := ["אמר", "רב", "זביד", "לא", "קשיא", "הא", "בכובי", "וכסי", "הא", "בסכיני", "והמניק", "בכובי", "וכסי", "לא", "יגע", "בסכיני", "והמניק", "נוטל", "ומכריז"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayTake (covered knifeLike : Bool) := !covered || knifeLike

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 21).take 3 = ["אמר", "רב", "זביד"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 7).take 2 = ["מגולה", "נוטל"]) ∧
    (mayTake false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 36).take 4 = ["בסכיני", "והמניק", "נוטל", "ומכריז"]) ∧
    (mayTake true true = true ∧ mayTake true false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HiddenVesselInTheRubbishHeap

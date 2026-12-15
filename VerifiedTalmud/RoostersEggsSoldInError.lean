import VerifiedTalmud.Catalog
/-! 7a:3. The first flag says he asked for fertilized eggs, the second that he got eggs a hen laid without a rooster. Rabbi Ammi treats the sale as a mistaken transaction only when both hold. Rabbi Ammi ruled that the sale was in error and must be returned: he got infertile eggs after asking for fertile ones. -/
namespace Talmud.RoostersEggsSoldInError
open Catalog

def words : List String := ["ההוא", "דאמר", "להו", "ביעי", "דדכרא", "למאן", "ביעי", "דדכרא", "למאן", "יהבו", "ליה", "ביעי", "דספנא", "מארעא", "אתא", "לקמיה", "דרבי", "אמי", "אמר", "להו", "מקח", "טעות", "הוא", "והדר"]

abbrev voidSale (askedFertile gotInfertile : Bool) : Bool := askedFertile && gotInfertile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 16).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (a g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 3).take 3 = ["ביעי", "דדכרא", "למאן"]) ∧
    (voidSale a g = true ↔ a = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 6 = ["אמר", "להו", "מקח", "טעות", "הוא", "והדר"]) ∧
    (voidSale true true = true ∧ voidSale false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoostersEggsSoldInError

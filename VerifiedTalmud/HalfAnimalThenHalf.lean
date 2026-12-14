import VerifiedTalmud.Catalog
/-! 26a:15. Measure the animal in halves of a common unit. Each partner starts with one half. The triple records sanctity, fitness for the altar and power to make a substitute. A true flag marks consecration completed in two stages. -/
namespace Talmud.HalfAnimalThenHalf
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "בהמה", "של", "שני", "שותפים", "הקדיש", "חציה", "שלו", "וחזר", "ולקח", "חציה", "אחרת", "והקדישה", "קדושה", "ואינה", "קריבה", "ועושה", "תמורה", "ותמורתה"]

abbrev rulings (deferred : Bool) := (true, !deferred, true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["הקדיש", "חציה", "שלו", "וחזר", "ולקח", "חציה", "אחרת"]) ∧
    (h + h = w → 2*h = w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 5 = ["קדושה", "ואינה", "קריבה", "ועושה", "תמורה"]) ∧
    (rulings d = (true,false,true) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HalfAnimalThenHalf

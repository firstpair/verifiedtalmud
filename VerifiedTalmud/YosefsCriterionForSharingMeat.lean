import VerifiedTalmud.Catalog
/-! 99a:7. Hold the other priestly qualifications fixed. Yosef reads eating as the relevant fitness. Even varying service fitness cannot restore the missing qualification. -/
namespace Talmud.YosefsCriterionForSharingMeat
open Catalog

def words : List String := ["רב", "יוסף", "אמר", "מכדי", "מאי", "יאכלנה", "יחלקנה", "לכתוב", "רחמנא", "יחלקנה", "מאי", "יאכלנה", "ש\"מ", "ראוי", "לאכילה", "חולק", "שאינו", "ראוי", "לאכילה", "אינו", "חולק"]

abbrev share (canEat _canServe : Bool) := canEat

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 3 = ["ראוי", "לאכילה", "חולק"]) ∧
    (share true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 5 = ["שאינו", "ראוי", "לאכילה", "אינו", "חולק"]) ∧
    (share false s = false ∧ share e true = share e false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.YosefsCriterionForSharingMeat

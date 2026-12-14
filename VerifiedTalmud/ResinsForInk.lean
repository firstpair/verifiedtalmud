import VerifiedTalmud.Catalog
/-! 23a:5. Rank one means fit and rank two means best. A true flag marks balsam resin. Only balsam is ranked above the rest in this statement. -/
namespace Talmud.ResinsForInk
open Catalog

def words : List String := ["ואריב\"ל", "כל", "השמנים", "יפין", "לדיו", "ושמן", "זית", "מן", "המובחר", "איבעיא", "להו", "לגבל", "או", "לעשן", "ת\"ש", "דתני", "רב", "שמואל", "בר", "זוטרי", "כל", "השמנים", "יפין", "לדיו", "ושמן", "זית", "מן", "המובחר", "בין", "לגבל", "בין", "לעשן", "רב", "שמואל", "בר", "זוטרא", "מתני", "הכי", "כל", "העשנים", "יפין", "לדיו", "ושמן", "זית", "מן", "המובחר", "אמר", "רב", "הונא", "כל", "השרפין", "יפין", "לדיו", "ושרף", "קטף", "יפה", "מכולם:"]

abbrev rank (balsam : Bool) : Nat := if balsam then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-zutra» then decide ((words.drop 32).take 4 = ["רב", "שמואל", "בר", "זוטרא"]) else
  if p = «rav-huna» then decide ((words.drop 46).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-shmuel-b-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 49).take 4 = ["כל", "השרפין", "יפין", "לדיו"]) ∧
    (1 ≤ rank b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-shmuel-b-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 53).take 4 = ["ושרף", "קטף", "יפה", "מכולם:"]) ∧
    (rank a < rank b ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ResinsForInk

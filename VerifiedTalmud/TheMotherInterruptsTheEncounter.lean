import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9a:7. The preceding narrative and aligned explanation identify Rabbi Yoḥanan and Reish Lakish’s son. Represent the mother’s analogy by the earlier event and the present gaze. The warning refers to Reish Lakish, the boy’s father. The mother intervenes. Her stated grounds leave the outcome without intervention undetermined. -/
namespace Talmud.TheMotherInterruptsTheEncounter
open Catalog

def words : List String := ["דל", "עיניה", "וחזא", "ביה", "אתיא", "אימיה", "אפיקתיה", "אמרה", "ליה", "תא", "מקמיה", "דלא", "ליעבד", "לך", "כדעבד", "לאבוך"]

abbrev fear924 (earlier gaze : Bool) := earlier && gaze

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["דל", "עיניה"]) else
  if p = «son-of-reish-lakish-taanit» then decide ((words.drop 3).take 1 = ["ביה"]) else
  if p = «mother-of-the-boy-taanit» then decide ((words.drop 5).take 1 = ["אימיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 1 = ["לאבוך"]) else
  false

theorem textualCase (earlier gaze : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «son-of-reish-lakish-taanit» = true ∧
     inPassage «mother-of-the-boy-taanit» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["דל", "עיניה", "וחזא", "ביה", "אתיא", "אימיה", "אפיקתיה"]) ∧
    (fear924 earlier gaze = true ↔ earlier = true ∧ gaze = true) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> cases gaze <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «son-of-reish-lakish-taanit» = true ∧
     inPassage «mother-of-the-boy-taanit» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 5 = ["דלא", "ליעבד", "לך", "כדעבד", "לאבוך"]) ∧
    (¬ (∀ outcome : Bool, fear924 true true = true → outcome = true) ∧ ¬ (∀ outcome : Bool, fear924 true true = true → outcome = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h => Bool.noConfusion (h false rfl), fun h => Bool.noConfusion (h true rfl)⟩

end Talmud.TheMotherInterruptsTheEncounter

import VerifiedTalmud.Catalog
/-! 55b:12. Shmuel defines the initial stage as a kiss, external contact of the organs. The flag marks such contact. It is like one who puts a finger on his lips: it is impossible not to press the flesh. The model combines the kiss with the unavoidable pressure. -/
namespace Talmud.ShmuelInitialStageIsAKiss
open Catalog

def words : List String := ["אמר", "שמואל", "העראה", "זו", "נשיקה", "משל", "לאדם", "שמניח", "אצבעו", "על", "פיו", "אי", "אפשר", "שלא", "ידחוק", "הבשר"]

abbrev initialStage (p : Person) (contact : Bool) : Bool := decide (p = «shmuel-(amora)») && contact
abbrev counts (kiss pressesFlesh : Bool) : Bool := kiss && pressesFlesh

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "שמואל", "העראה", "זו", "נשיקה"]) ∧
    (initialStage «shmuel-(amora)» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 11 = ["משל", "לאדם", "שמניח", "אצבעו", "על", "פיו", "אי", "אפשר", "שלא", "ידחוק", "הבשר"]) ∧
    (counts true (initialStage «shmuel-(amora)» c) = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShmuelInitialStageIsAKiss

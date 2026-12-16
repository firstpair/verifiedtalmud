import VerifiedTalmud.Catalog
/-! 42b:1. Count one diner plus n companions. During the meal each recites independently. Afterwards a single diner represents all. The first field identifies the diner blessing the wine after the meal and the second the diner blessing the incense. -/
namespace Talmud.WineForEachOrForAll
open Catalog

def words : List String := ["בא", "להם", "יין", "בתוך", "המזון", "כל", "אחד", "ואחד", "מברך", "לעצמו", "אחר", "המזון", "אחד", "מברך", "לכולם", "והוא", "אומר", "על", "המוגמר", "ואע\"פ", "שאין", "מביאין", "את", "המוגמר", "אלא", "לאחר", "סעודה:"]

abbrev speakers570 (afterMeal : Bool) (extra : Nat) := if afterMeal then 1 else extra+1
abbrev duties570 (speaker : Nat) := (speaker,speaker)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 15 = ["בא", "להם", "יין", "בתוך", "המזון", "כל", "אחד", "ואחד", "מברך", "לעצמו", "אחר", "המזון", "אחד", "מברך", "לכולם"]) ∧
    (speakers570 false n - speakers570 true n = n) := by
  refine ⟨by decide, ?_⟩
  simp [speakers570]

theorem consequence (s : Nat) :
    ((words.drop 15).take 4 = ["והוא", "אומר", "על", "המוגמר"]) ∧
    ((duties570 s).1 = (duties570 s).2) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.WineForEachOrForAll

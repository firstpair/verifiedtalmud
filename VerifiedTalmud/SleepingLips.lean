import VerifiedTalmud.Catalog
/-! 97a:1. Separate the teaching from the variant attribution of its prooftext. -/
namespace Talmud.SleepingLips
open Catalog

def verse : List String := ["וחכך", "כיין", "הטוב", "הולך", "לדודי", "למישרים", "דובב", "שפתי", "ישנים"]

def teaching (speaker : Person) (quoted stirred : Prop) :=
  speaker = «shimon-bar-yochai» ∧ (quoted → stirred)

theorem contra (q m : Prop) (h : teaching «shimon-bar-yochai» q m) (n : ¬ m) : ¬ q := fun x => n (h.2 x)

def prooftext (bySimeon : Prop) (speaker : Person) (line : List String) :=
  (bySimeon → speaker = «simeon-b-the-nazir») ∧ line = verse

theorem ending (p : Person) (l : List String) (a : Prop) (h : prooftext a p l) :
    l.drop 6 = ["דובב","שפתי","ישנים"] := by
  rw [h.2]
  decide

theorem variant (p : Person) (l : List String) (h : prooftext True p l) :
    p = «simeon-b-the-nazir» ∧ l = verse := ⟨h.1 trivial,h.2⟩

end Talmud.SleepingLips

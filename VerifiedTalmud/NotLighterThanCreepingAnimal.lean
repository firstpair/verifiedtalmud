import VerifiedTalmud.Catalog
/-! 56b:8. The first flag marks impurity for which the nazirite shaves, the second impurity at least as severe as that of a creeping animal. Rabbi Meir holds one liable whenever the second holds, even without shaving. Severity is measured in days of impurity: corpse impurity lasts seven days, a creeping animal’s until evening, counted as one. The numbers come from the Torah, not this passage. -/
namespace Talmud.NotLighterThanCreepingAnimal
open Catalog

def words : List String := ["א\"ר", "מאיר", "לא", "תהא", "זו", "קלה", "מן", "השרץ:"]

abbrev liableR (naziriteShaves asSevereAsCreeper : Bool) := naziriteShaves || asSevereAsCreeper
abbrev notLighter (corpseDays creeperDays : Nat) : Prop := creeperDays ≤ corpseDays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 4 = ["מאיר", "לא", "תהא", "זו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 5 = ["לא", "תהא", "זו", "קלה", "מן"]) ∧
    (liableR false true = true ∧ liableR true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 3 = ["מאיר", "לא", "תהא"]) ∧
    (c = 7 → s = 1 → notLighter c s) := by
  refine ⟨by decide, ?_⟩
  unfold notLighter
  omega

end Talmud.NotLighterThanCreepingAnimal

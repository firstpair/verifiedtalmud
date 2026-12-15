import VerifiedTalmud.Catalog
/-! 45b:6. Pair each reported reason for silence with both possible stances of Reish Lakish. True represents disagreement. Keep drinking and waiting as alternative reports. Neither supplies a statement of position. -/
namespace Talmud.TwoExplanationsOfLakishsSilence
open Catalog

def words : List String := ["מכלל", "דפליג", "עליה", "ר\"ל", "איכא", "דאמרי", "מישתא", "הוה", "שתי", "ליה", "ושתיק", "ליה", "ואיכא", "דאמרי", "מישהא", "הוה", "שהי", "ליה", "ושתיק", "ליה"]

abbrev silentParty := «rabbi-shimon-b-lakish»
inductive Circumstance where | drinking | waiting deriving DecidableEq
abbrev possible := [(Circumstance.drinking,true),(.drinking,false),(.waiting,true),(.waiting,false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (c : Circumstance) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["מכלל", "דפליג", "עליה", "ר\"ל"] ∧
     (words.drop 6).take 6 = ["מישתא", "הוה", "שתי", "ליה", "ושתיק", "ליה"] ∧
     (words.drop 14).take 6 = ["מישהא", "הוה", "שהי", "ליה", "ושתיק", "ליה"]) ∧
    (silentParty = «rabbi-shimon-b-lakish» ∧ (c,true) ∈ possible ∧ (c,false) ∈ possible) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 6 = ["מישתא", "הוה", "שתי", "ליה", "ושתיק", "ליה"] ∧
     (words.drop 14).take 6 = ["מישהא", "הוה", "שהי", "ליה", "ושתיק", "ליה"]) ∧
    ((.drinking,d) ∈ possible ∧ (.waiting,d) ∈ possible) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoExplanationsOfLakishsSilence

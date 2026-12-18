import VerifiedTalmud.Catalog
import VerifiedTalmud.HeirWhoCannotSubstitute
/-! 90b:14. Read the introduction with the voice dispute at 90b:13 and the answer at 91a:1. With Rabbi Yehuda’s rule the penalty need not depend on classifying speech as action. At 91a:2–3 the tanna may accept the penalty rule while departing from Rabbi Yehuda on heirs. Test those two positions independently. -/
namespace Talmud.YohananChallengesTheVoiceExemption
open Catalog

def words : List String := ["איתיביה", "רבי", "יוחנן", "לריש", "לקיש"]

abbrev penalty1345 := Talmud.HeirWhoCannotSubstitute.lashes
abbrev heir1345 := Talmud.HeirWhoCannotSubstitute.heirSubstitutes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (noAct : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["איתיביה", "רבי", "יוחנן", "לריש", "לקיש"]) ∧
    (penalty1345 noAct true = true ∧ (penalty1345 noAct false = true ↔ noAct = false)) := by
  refine ⟨by decide, ?_⟩
  cases noAct <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 2 = ["לריש", "לקיש"]) ∧
    (penalty1345 true true = true ∧ heir1345 true true = false ∧ heir1345 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananChallengesTheVoiceExemption

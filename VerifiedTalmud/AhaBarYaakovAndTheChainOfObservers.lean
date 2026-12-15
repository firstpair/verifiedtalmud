import VerifiedTalmud.Catalog
/-! 10b:15. The final words name Rav Aha bar Yaakov. The row of observers appears on Chullin 11a:1. Use the continuation on 11a as context. Model unanimity about an unchanged mark by requiring every report to be affirmative. -/
namespace Talmud.AhaBarYaakovAndTheChainOfObservers
open Catalog

def words : List String := ["ורב", "אחא", "בר", "יעקב"]

abbrev teacher := «rav-aha-b-yaakov»
abbrev relayed (reports : List Bool) := reports.all id

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 0).take 4 = ["ורב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["ורב", "אחא", "בר", "יעקב"]) ∧
    (teacher = «rav-aha-b-yaakov» ∧ words.length = 4 ∧ words.drop 4 = []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (xs ys : List Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["ורב", "אחא", "בר", "יעקב"]) ∧
    (relayed (xs ++ false :: ys) = false) := by
  refine ⟨by decide, ?_⟩
  simp [relayed]

end Talmud.AhaBarYaakovAndTheChainOfObservers

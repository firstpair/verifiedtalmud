import VerifiedTalmud.Catalog
/-! 14b:22. Number the interval for descending and rinsing one and the following interval two, as explained by the edition. The objection places the dispute in interval two. The reply calls the first of those intervals itself “afterward”. The labels indicate sequence, not measured duration. -/
namespace Talmud.AfterwardNamesTheDisputedInterval
open Catalog

def words : List String := ["והא", "אח\"כ", "קתני", "ה\"ק", "וזהו", "אח\"כ", "שנחלקו", "ר\"ע", "וחכמים"]

abbrev disputed (laterReading : Bool) : Nat := if laterReading then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["והא", "אח\"כ", "קתני"]) ∧
    (disputed true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["וזהו", "אח\"כ", "שנחלקו", "ר\"ע", "וחכמים"]) ∧
    (disputed false = 1 ∧ disputed false < disputed true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterwardNamesTheDisputedInterval

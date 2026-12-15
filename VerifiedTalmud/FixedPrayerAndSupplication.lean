import VerifiedTalmud.Catalog
/-! 28b:13. Model the reported implication alone. Leave the definition of fixed prayer for the ensuing discussion. Exhibit both assignments compatible with the sentence when its antecedent fails. -/
namespace Talmud.FixedPrayerAndSupplication
open Catalog

def words : List String := ["ר\"א", "אומר", "העושה", "תפלתו", "קבע", "אין", "תפלתו", "תחנונים"]

abbrev consistent (fixed supplication : Bool) := !fixed || !supplication

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ר\"א"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["ר\"א", "אומר", "העושה", "תפלתו", "קבע"] ∧
     (words.drop 5).take 3 = ["אין", "תפלתו", "תחנונים"]) ∧
    (consistent true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 3 = ["אין", "תפלתו", "תחנונים"]) ∧
    (consistent false true = true ∧ consistent false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedPrayerAndSupplication

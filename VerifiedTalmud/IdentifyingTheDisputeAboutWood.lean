import VerifiedTalmud.Catalog
/-! 49a:9. Read the initial abbreviation according to the aligned translation as Rabbi Eliezer. The following term names the Rabbis. Check the subject qualifier after the two party labels. The clause identifies the comparison without restating either ruling. -/
namespace Talmud.IdentifyingTheDisputeAboutWood
open Catalog

def words : List String := ["אלא", "ר\"א", "ורבנן", "דעצים"]

abbrev dispute := words.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["אלא", "ר\"א", "ורבנן", "דעצים"]) ∧
    (dispute.take 2 = ["ר\"א","ורבנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 2 = ["ורבנן", "דעצים"]) ∧
    (dispute.drop 2 = ["דעצים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdentifyingTheDisputeAboutWood

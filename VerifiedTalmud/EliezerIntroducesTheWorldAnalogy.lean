import VerifiedTalmud.Catalog
/-! 25a:15. Expand the abbreviation as Eliezer following the aligned reading and the exchange on the next side. Only the subject follows the reporting formula on this side. The comparison continues on 25b. -/
namespace Talmud.EliezerIntroducesTheWorldAnalogy
open Catalog

def words : List String := ["תניא", "ר\"א", "אומר", "עולם"]

abbrev teacher := «rabbi-eliezer-b-hyrcanus»
abbrev reporting := words.take 3
abbrev subject := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["תניא", "ר\"א", "אומר"]) ∧
    (teacher = «rabbi-eliezer-b-hyrcanus» ∧ reporting.head? = some "תניא" ∧ reporting.getLast? = some "אומר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 2 = ["אומר", "עולם"]) ∧
    (subject = ["עולם"] ∧ subject.drop 1 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerIntroducesTheWorldAnalogy

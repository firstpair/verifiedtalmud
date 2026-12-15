import VerifiedTalmud.Catalog
/-! 7b:20. The challenge introduces Eliezer. The case of the two sisters and the response follow on Niddah 8a. Separate accepting a ruling from counting it as a further independent case. This tests the challenge without settling how the list was compiled. -/
namespace Talmud.AnotherCaseForEliezersList
open Catalog

def words : List String := ["ותו", "ליכא", "והאיכא", "דתנן", "ר\"א", "אומר"]

abbrev teacher := «rabbi-eliezer-b-hyrcanus»
abbrev extendsList (accepted alreadyIncluded : Bool) := accepted && !alreadyIncluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["ותו", "ליכא", "והאיכא", "דתנן", "ר\"א", "אומר"]) ∧
    (teacher = «rabbi-eliezer-b-hyrcanus» ∧ words.take 2 = ["ותו","ליכא"] ∧ words.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 2 = ["ותו", "ליכא"]) ∧
    (extendsList a i = true ↔ a = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

end Talmud.AnotherCaseForEliezersList

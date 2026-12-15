import VerifiedTalmud.Catalog
/-! 16b:15. They brought him up to a tribunal to be judged; the flags mark the arrest and the tribunal. Rabbi Eliezer (ר״א), settled as Rabbi Eliezer ben Hyrcanus by the well-known story that follows and by the parallel in the Tosefta; anyone the model marks as arrested is he. -/
namespace Talmud.RabbiEliezerArrestedForHeresy
open Catalog

def words : List String := ["ת\"ר", "כשנתפס", "ר\"א", "למינות", "העלהו", "לגרדום", "לידון", "אמר", "לו", "אותו", "הגמון", "זקן", "שכמותך", "יעסוק", "בדברים", "בטלים", "הללו"]

abbrev chargedBefore (arrested tribunal : Bool) : Bool := arrested && tribunal
abbrev arrestedOne (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["ר\"א"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 3 = ["העלהו", "לגרדום", "לידון"]) ∧
    (chargedBefore true true = true ∧ chargedBefore false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 3 = ["כשנתפס", "ר\"א", "למינות"]) ∧
    (∀ p : Person, arrestedOne p = true → p = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiEliezerArrestedForHeresy

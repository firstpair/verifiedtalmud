import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11b:28. The incident cited is of Rabbi Eliezer, the Tanna, who went to his disciple; anyone the model marks as the visitor is he. The teacher went to the disciple’s place, so what he saw and said there shows his ruling on the disciple’s alleyway; the flags mark that the teacher went and that the host was his disciple. -/
namespace Talmud.TeacherVisitsHisDiscipleYoseiBenPerida
open Catalog

def words : List String := ["ת\"ש", "מעשה", "ברבי", "אליעזר", "שהלך", "אצל", "רבי", "יוסי", "בן", "פרידא", "תלמידו"]

abbrev visitsDisciple (p : Person) : Bool := decide (p = «rabbi-eliezer-b-hyrcanus»)
abbrev evidenceFromVisit (teacherWent hostIsDisciple : Bool) : Bool := teacherWent && hostIsDisciple

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["ברבי", "אליעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yosei-b-perida» then decide ((words.drop 6).take 4 = ["רבי", "יוסי", "בן", "פרידא"]) else
  false

theorem textualCase  :
    (participant «rabbi-yosei-b-perida» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 4 = ["מעשה", "ברבי", "אליעזר", "שהלך"]) ∧
    (∀ p : Person, visitsDisciple p = true → p = «rabbi-eliezer-b-hyrcanus»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (t : Bool) :
    (participant «rabbi-yosei-b-perida» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["אצל", "רבי", "יוסי", "בן", "פרידא", "תלמידו"]) ∧
    (evidenceFromVisit true true = true ∧ evidenceFromVisit t false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TeacherVisitsHisDiscipleYoseiBenPerida

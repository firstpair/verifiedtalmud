import VerifiedTalmud.Catalog
/-! 102b:1–2. Model Eliezer’s alternative before slaughter and apply the following unqualified clause to both branches after slaughter. Discard denotes spilling the blood and burning the meat when the discovery follows slaughter. -/
namespace Talmud.EliezerAndTheFallbackForAnotherSin
open Catalog

def paragraph1 : List String := ["ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "ר'", "אליעזר", "אומר", "יקריב", "שאם", "אינו", "בא", "על", "חטא", "זה", "הרי", "הוא", "בא", "על", "חטא", "אחר"]
def paragraph2 : List String := ["משנשחט", "נודע", "לו", "הדם", "ישפך", "והבשר", "ישרף"]

def words : List String := paragraph1 ++ paragraph2
inductive Outcome where | graze | offer | discard deriving DecidableEq
abbrev teacher := «rabbi-eliezer-b-hyrcanus»
abbrev disposition (eliezer slaughtered : Bool) := if slaughtered then Outcome.discard else if eliezer then .offer else .graze

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["ירעה", "עד", "שיסתאב", "וימכר"] ∧
     (words.drop 7).take 4 = ["ר'", "אליעזר", "אומר", "יקריב"] ∧
     (words.drop 17).take 6 = ["הרי", "הוא", "בא", "על", "חטא", "אחר"]) ∧
    (teacher = «rabbi-eliezer-b-hyrcanus» ∧ (disposition true s ≠ disposition false s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 7 = ["משנשחט", "נודע", "לו", "הדם", "ישפך", "והבשר", "ישרף"]) ∧
    (disposition e s = .discard ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.EliezerAndTheFallbackForAnotherSin

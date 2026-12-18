import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ResumeSequence
open Catalog

/- SOURCE: Yoma 60a:9–10.
MODELING: For a single interrupted stage compare resumption according to Elazar and Shimon with restarting that whole stage. Count completed and remaining actions only. -/

def resumeSequence (p : Person) (total : Nat) (done : Nat) (left : Nat) := (p=«shimon-bar-yochai» ∨ p=«rabbi-elazar-b-shamua») ∧ (done<total ∧ done+left=total)

def attribution10 : List String := ["וכן", "בהיכל", "וכן", "במזבח", "הזהב", "שכולן", "כפרה", "בפני", "עצמן", "רבי", "אלעזר", "ור\"ש", "אומרים", "ממקום", "שפסק", "משם", "הוא", "מתחיל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((attribution10.drop 9).take 2 = ["רבי", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((attribution10.drop 11).take 1 = ["ור\"ש"]) else
  false

theorem criterion (total : Nat) (done : Nat) (left : Nat) (p : Person) (h : resumeSequence p total done left) : (participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (total-left=done ∧ 0<left) := by
  refine ⟨by decide, ?_⟩
  unfold resumeSequence at *
  grind

theorem consequence (total : Nat) (done : Nat) (left : Nat) (p : Person) (h : resumeSequence p total done left) : (participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (total=left ↔ done=0) := by
  refine ⟨by decide, ?_⟩
  unfold resumeSequence at *
  grind

end Talmud.ResumeSequence

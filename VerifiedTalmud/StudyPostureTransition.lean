import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudyPostureTransition
open Catalog

/- SOURCE: Megillah 21a:16.
MODELING: Use an ordinal timeline from the era of Moses to the change after Gamliel. The report of seated learning after the change is not a ban on standing. -/

def earlier (p : Person) (start : Nat) (transition : Nat) (lesson : Nat) (seated : Prop) := p=«moses» ∧ start≤lesson ∧ (lesson<transition → ¬seated)

def attribution16 : List String := ["ת\"ר", "מימות", "משה", "ועד", "רבן", "גמליאל", "לא", "היו", "למדין", "תורה", "אלא", "מעומד", "משמת", "רבן", "גמליאל", "ירד", "חולי", "לעולם", "והיו", "למדין", "תורה", "מיושב", "והיינו", "דתנן", "משמת", "רבן", "גמליאל", "בטל", "כבוד", "תורה"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel-hazaken-(i)» then decide ((attribution16.drop 3).take 3 = ["ועד", "רבן", "גמליאל"]) else
  false

theorem datingSeatedStudy (start : Nat) (transition : Nat) (lesson : Nat) (seated : Prop) : (participant «rabban-gamliel-hazaken-(i)» = true) ∧
    (earlier «moses» start transition lesson seated → seated → transition≤lesson) := by
  refine ⟨by decide, ?_⟩
  unfold earlier at *
  grind

theorem datingStandingStudy (start : Nat) (transition : Nat) (lesson : Nat) : (participant «rabban-gamliel-hazaken-(i)» = true) ∧
    (start≤lesson → (earlier «moses» start transition lesson True ↔ transition≤lesson) ∧ earlier «moses» start transition lesson False) := by
  refine ⟨by decide, ?_⟩
  unfold earlier at *
  grind

end Talmud.StudyPostureTransition

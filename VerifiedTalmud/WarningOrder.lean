import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WarningOrder
open Catalog
set_option autoImplicit false

def sequence (p : Person) (w d n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (w<d ∧ d<n)

def attribution20 : List String := ["כדתניא", "ר\"א", "אומר", "לא", "מתו", "בני", "אהרן", "אלא", "על", "שהורו", "הלכה", "בפני", "משה", "רבן", "מאי", "דרוש", "(", "ויקרא", "א,", "ז)", "ונתנו", "בני", "אהרן", "הכהן", "אש", "על", "המזבח", "אע\"פ", "שהאש", "יורדת", "מן", "השמים", "מצוה", "להביא", "מן", "ההדיוט"]

def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((attribution20.drop 5).take 3 = ["בני", "אהרן", "אלא"]) else
  if p = «moses» then decide ((attribution20.drop 12).take 1 = ["משה"]) else
  false

theorem before (w d n : Nat) (x : sequence «rabbi-eliezer-b-hyrcanus» w d n) : (participant «aaron» = true ∧
     participant «moses» = true) ∧
    (w+2≤n ∧ ¬(n≤d)) := by
  refine ⟨by decide, ?_⟩
  unfold sequence at *
  grind

theorem alternative (w d n : Nat) (a b : Prop) (x : sequence «rabbi-eliezer-b-hyrcanus» w d n) (h : a → n≤d) (k : a ∨ b) : (participant «aaron» = true ∧
     participant «moses» = true) ∧
    (¬a ∧ b) := by
  refine ⟨by decide, ?_⟩
  unfold sequence at *
  grind

end Talmud.WarningOrder

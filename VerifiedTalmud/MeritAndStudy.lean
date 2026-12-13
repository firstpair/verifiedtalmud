import VerifiedTalmud.Catalog

namespace Talmud.MeritAndStudy
open Catalog
set_option autoImplicit false

/-! Sotah 21a:10–11 and 14–15. Distinguish protection
from misfortune, rescue from wrongdoing, and retention of merit.
Test consequences within the named explanations. -/
inductive Reading where | broad | narrow

def author : Reading → Person
  | .broad => «rav-yosef-b-chiyya»
  | .narrow => «rava»

/-- This predicate concerns rescue from wrongdoing only.
Prior merit is assumed. -/
def saves (v : Reading) (torah active : Prop) :=
  match v with
  | .broad => torah ∨ active
  | .narrow => torah ∧ active

theorem separation (v w : Reading) (hv : author v = «rav-yosef-b-chiyya»)
    (hw : author w = «rava») (t a : Prop) :
    (saves v t a ∧ ¬ saves w t a) ↔ ¬ (t ↔ a) := by
  cases v <;> cases w <;>
    simp [author,«rav-yosef-b-chiyya»,«rava»,saves] at *
  grind

theorem agreement (t a : Prop) :
    (∀ v, saves v t a) ↔ t ∧ a := by
  constructor
  · exact fun h => h .narrow
  · rintro h v
    cases v <;> simp [saves,h]

/-- Neither scholar's activity at the relevant moment is
specified merely by calling him a scholar. -/
def fits (r : Reading) (studying : Person → Prop) :=
  ¬ saves r True (studying «doeg») ∧ ¬ saves r True (studying «achitofel»)

theorem named_counterexamples (v : Reading) (active : Person → Prop) :
    fits v active ↔ author v = «rava» ∧ ¬ active «doeg» ∧ ¬ active «achitofel» := by
  cases v <;> simp [fits,saves,author,«rava»,«rav-yosef-b-chiyya»]

theorem no_schedule (v : Reading) :
    (∃ active, fits v active) ↔ author v ≠ «rav-yosef-b-chiyya» := by
  constructor
  · rintro ⟨a,h⟩
    have k := (named_counterexamples v a).mp h
    rw [k.1]
    decide
  · intro h
    refine ⟨fun _ => False,?_⟩
    cases v <;> simp [author,fits,saves] at *

/-- The contrast between Menahem's reading and the inference
ascribed to Doeg and Ahithophel about David. -/
def retained (reader subject : Person) (torah deed : Person → Prop) (sin : Prop) :=
  (reader = «rabbi-menahem-b-r-yose» ∧ torah subject) ∨
  (¬ sin ∧ (torah subject ∨ deed subject))

theorem disputed_retention (t d : Person → Prop) (sin : Prop) :
    (retained «rabbi-menahem-b-r-yose» «king-david» t d sin ∧
     ¬ retained «doeg» «king-david» t d sin ∧
     ¬ retained «achitofel» «king-david» t d sin) ↔ sin ∧ t «king-david» := by
  simp [retained,«rabbi-menahem-b-r-yose»,«doeg»,«achitofel»]
  grind

theorem retained_without_rescue (v : Reading) (h : author v = «rava»)
    (p : Person) (t d : Person → Prop) (study : t p) :
    retained «rabbi-menahem-b-r-yose» p t d True ∧ ¬ saves v True False := by
  cases v <;> simp [author,«rav-yosef-b-chiyya»,«rava»,saves,retained,study] at *

end Talmud.MeritAndStudy

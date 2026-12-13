import VerifiedTalmud.Catalog

namespace Talmud.ScopeOfPrecedent
open Catalog
set_option autoImplicit false

/-! Yevamot 116b:5–16. SOURCE: the suggested correspondence
between disputes and the two replies. Restrict to crossing by boat
or bridge, and compare testimony at home and from another country.
The initial geographical objection precedes Beit Hillel's retraction. -/
inductive Scope where | precedent | allRivers

def named : Scope → Option Person
  | .precedent => some «rabbi-hananya-b-akiva»
  | .allRivers => none

def forbidden (s : Scope) (jordan boat : Prop) :=
  boat ∧ (jordan ∨ s = .allRivers)

theorem disputed_crossings (s : Scope) (h : named s = some «rabbi-hananya-b-akiva»)
    (jordan boat : Prop) :
    (¬ (forbidden s jordan boat ↔ forbidden .allRivers jordan boat)) ↔ ¬ jordan ∧ boat := by
  cases s <;> simp [named,forbidden] at *
  grind

theorem cannot_identify (s : Scope) (jordan boat : Prop) :
    (∀ v, forbidden v jordan boat ↔ forbidden s jordan boat) ↔ (jordan ∨ ¬ boat) := by
  constructor
  · intro h
    have x := (h .precedent).trans (h .allRivers).symm
    simp [forbidden] at x
    grind
  · intro h v
    unfold forbidden
    grind

/-- MODELING: alternative grounds for accepting testimony at a
distance. Either regular traffic or independent care can suffice. -/
def accepted (localReport caravans careful : Prop) :=
  localReport ∨ caravans ∨ careful

def extendsToDistant (caravans careful : Prop) :=
  ∀ localReport, accepted localReport caravans careful

theorem enough_either (traffic care : Prop) :
    extendsToDistant traffic care ↔ traffic ∨ care := by
  constructor
  · intro h
    simpa [accepted] using h False
  · exact fun h _ => Or.inr h

theorem cannot_identify_reason (t c t' c' : Prop) :
    (∀ place, accepted place t c ↔ accepted place t' c') ↔
    ((t ∨ c) ↔ (t' ∨ c')) := by
  constructor
  · intro h
    simpa [accepted] using h False
  · intro h place
    unfold accepted
    rw [h]

/-- Both directions of the proposed analogy have counterexamples. -/
theorem careful_but_restricted (s : Scope) (h : named s = some «rabbi-hananya-b-akiva») :
    extendsToDistant False True ∧ ¬ forbidden s False True := by
  rw [enough_either]
  cases s <;> simp [named,forbidden] at *

theorem distant_but_general :
    ¬ extendsToDistant False False ∧ forbidden .allRivers False True := by
  simp [enough_either,forbidden]

theorem independent (testimony decree : Prop) :
    ∃ (care : Prop) (s : Scope), (extendsToDistant False care ↔ testimony) ∧
      (forbidden s False True ↔ decree) := by
  by_cases h : decree
  · exact ⟨testimony,.allRivers,by simp [enough_either,forbidden,h]⟩
  · exact ⟨testimony,.precedent,by simp [enough_either,forbidden,h]⟩

end Talmud.ScopeOfPrecedent

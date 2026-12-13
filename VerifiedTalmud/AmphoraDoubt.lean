import VerifiedTalmud.Catalog

namespace Talmud.AmphoraDoubt
open Catalog
set_option autoImplicit false

/-! Only the intact first amphora. First bit: hidden.
Second bit: covered. None represents burning it. -/
abbrev Jar := Bool × Bool
inductive Policy where | protect | leave | expose
def authority : Policy → Person
  | .protect => «rabbi-eliezer-b-hyrcanus»
  | .leave => «rabban-gamliel»
  | .expose => «rabbi-yehoshua-b-hananyah»

def result (p : Policy) (j : Jar) : Jar :=
  match p with
  | .protect => (true,true)
  | .leave => j
  | .expose => (false,false)

def consistent (j : Jar) (out : Option Jar) :=
  ∃ p, out = some (result p j)

theorem surviving (j : Jar) : ¬consistent j none := by
  simp [consistent]

theorem shared_outcome (j : Jar) :
    ¬ ∃ x, ∀ p, result p j = x := by
  rintro ⟨x,k⟩
  exact (by decide : (true,true) ≠ (false,false)) ((k .protect).trans (k .expose).symm)

private theorem allPolicies (P : Policy → Prop) :
    (∀ p, P p) ↔ P .protect ∧ P .leave ∧ P .expose := by
  constructor
  · exact fun f => ⟨f _,f _,f _⟩
  · rintro ⟨a,b,c⟩ p
    cases p <;> assumption

theorem untouched (j : Jar) :
    (∀ p, result p j = j → authority p = «rabban-gamliel») ↔ j.1 ≠ j.2 := by
  rcases j with ⟨a,b⟩
  cases a <;> cases b <;> simp [result,authority,allPolicies] <;> decide

theorem extremes (j : Jar) (h : j ≠ (true,true)) (p : Policy) :
    result p j = (true,true) ↔ authority p = «rabbi-eliezer-b-hyrcanus» := by
  cases p <;> simp [result,authority,h] <;> decide

theorem exposure (j : Jar) (h : j ≠ (false,false)) (p : Policy) :
    result p j = (false,false) ↔ authority p = «rabbi-yehoshua-b-hananyah» := by
  cases p <;> simp [result,authority,h] <;> decide

theorem not_exhaustive (j : Jar) (a : Bool) (h : (a,!a) ≠ j) :
    ¬consistent j (some (a,!a)) := by
  rintro ⟨p,k⟩
  cases p <;> cases a <;> simp [result] at k h
  all_goals contradiction

end Talmud.AmphoraDoubt

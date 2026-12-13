import VerifiedTalmud.Catalog


namespace Talmud.PriestRemainder
open Catalog
set_option autoImplicit false

/-! Parallel accounts distinguished by the destination of the
remainder. Word choice is an explicit interpretive premise. -/
inductive View where | sages | father | son
def authority : View → Option Person
  | .sages => none
  | .father => some «shimon-bar-yochai»
  | .son => some «rabbi-elazar-b-shimon»

def predicts (v : View) (separate below : Prop) :=
  match v with
  | .sages => ¬separate
  | .father => separate ∧ ¬below
  | .son => separate ∧ below

def fits (v : View) (strict : Prop) :=
  ∃ b : Prop, (strict → b) ∧ predicts v True b

theorem distinguish (v : View) (s : Prop) :
    fits v s ↔ authority v = some «rabbi-elazar-b-shimon» ∨
      (authority v = some «shimon-bar-yochai» ∧ ¬s) := by
  have d : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  cases v <;> simp [fits,predicts,authority,d,Ne.symm d]
  case son => exact ⟨True,fun _ => trivial,trivial⟩
  case father =>
    constructor
    · rintro ⟨b,f,n⟩
      exact fun h => n (f h)
    · intro h
      exact ⟨False,h,id⟩

theorem objection (s : Prop) :
    (fits .father s ∧ fits .son s) ↔ ¬s := by
  have d : «shimon-bar-yochai» ≠ «rabbi-elazar-b-shimon» := by decide
  simp [distinguish,authority,d]

theorem separation (s : Prop) : ¬fits .sages s := by
  simp [fits,predicts]

def mixed (wife husband whole eaten : Prop) :=
  (wife → ¬ whole) ∧ (husband → ¬ eaten)

theorem shares (w h : Prop) :
    (∀ a b, mixed w h a b → ¬a ∧ ¬b) ↔ w ∧ h := by
  constructor
  · intro k
    have i := k (¬w) (¬h) ⟨fun x f => f x, fun x f => f x⟩
    exact ⟨Classical.byContradiction i.1,Classical.byContradiction i.2⟩
  · rintro ⟨a,b⟩ _ _ ⟨x,y⟩
    exact ⟨x a,y b⟩

inductive Exchange where | question | reply
def questioner : Exchange → Option Person
  | .question => some «rebbi-abba-b-cohen»
  | .reply => none

theorem exchange (e : Exchange) :
    (fits .father (e = .reply) ∧ fits .son (e = .reply)) ↔
    questioner e = some «rebbi-abba-b-cohen» := by
  rw [objection]
  cases e <;> simp [questioner]

end Talmud.PriestRemainder

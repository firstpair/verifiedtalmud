import VerifiedTalmud.Catalog

namespace Talmud.ContractConditions
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Kiddushin 3:2:3, 3:3:1–4.
Keep performance, legal treatment of prevention, and the language
that makes a condition operative separate. -/

/-- SOURCE: only the deadline clause is in question. The promised
property and all other requirements are assumed satisfied. -/
inductive Prevention where | nonperformance | credited
  deriving DecidableEq

def preventionView : Prevention → Person
  | .nonperformance => «rabbi-yochanan-b-napacha»
  | .credited => «rabbi-shimon-b-lakish»

def met (v : Prevention) (completed blocked : Bool) : Prop :=
  completed ∨ (blocked ∧ v = .credited)

theorem split_on_prevention (x y : Prevention)
    (a : preventionView x = «rabbi-yochanan-b-napacha»)
    (b : preventionView y = «rabbi-shimon-b-lakish») (done stopped : Bool) :
    (¬ (met x done stopped ↔ met y done stopped)) ↔ done = false ∧ stopped := by
  cases x <;> cases y <;>
    simp [preventionView,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,met] at * <;> grind

theorem secure_failure (done stopped : Bool) :
    (∀ v, ¬ met v done stopped) ↔ done = false ∧ stopped = false := by
  constructor
  · intro h
    simpa [met] using h .credited
  · rintro ⟨hd,hs⟩ v
    simp [met,hd,hs]

/-- SOURCE: Rabbi Meir's baraita about rain, the anonymous literal
reading, and postponement until after rain. Analyze the first report
before the later stringency reading. -/
inductive Words where | single | doubled | afterRain
  deriving DecidableEq

inductive Interpretation where | literal | formal
  deriving DecidableEq

def speaker : Interpretation → Option Person
  | .literal => none
  | .formal => some «rabbi-meir»

def effective (v : Interpretation) (w : Words) (rain : Bool) : Prop :=
  rain ∨ (w = .single ∧ v = .formal)

theorem only_difference (v : Interpretation) (h : speaker v = some «rabbi-meir»)
    (w : Words) (r : Bool) :
    (¬ (effective v w r ↔ effective .literal w r)) ↔ w = .single ∧ r = false := by
  cases v <;> simp [speaker,effective] at *

theorem drafting_equivalence (w : Words) :
    (∀ v rain, effective v w rain ↔ effective v .afterRain rain) ↔
      w = .doubled ∨ w = .afterRain := by
  constructor
  · intro h
    have k := h .formal false
    cases w <;> simp [effective] at *
  · rintro (rfl|rfl) v rain <;> simp [effective]

/-- MODELING: Rabbi Mana's two-sided restriction in the dry case.
A positive conclusion about either suitor requires the corresponding
reading to be secure against both possibilities, with no other obstacle. -/
def secure (w : Words) (rain first : Bool) :=
  ∀ v, effective v w rain ↔ first = true

theorem neither_secure (w : Words) (rain : Bool) :
    (¬ secure w rain true ∧ ¬ secure w rain false) ↔ w = .single ∧ rain = false := by
  constructor
  · intro h
    by_cases r : rain = true
    · exact False.elim (h.1 (by simp [secure,effective,r]))
    cases w <;> simp [secure,effective,r] at *
  · rintro ⟨rfl,rfl⟩
    constructor
    · intro h
      simpa [effective] using h .literal
    · intro h
      simpa [effective] using h .formal

/-- SOURCE: the special share versus the ordinary inheritance.
The negative branch in the precedent protects an alternative share.
The special grant alone does not specify the fate of the remainder. -/
structure Grant where
  special : Bool → Prop
  ordinary : Bool → Prop

def positiveClause (g : Grant) := g.special true ∧ ¬ g.special false

theorem fallback_undetermined (award : Bool) :
    ∃ g, positiveClause g ∧ (g.ordinary false ↔ award = true) := by
  exact ⟨⟨fun b => b = true,fun _ => award = true⟩,⟨rfl,by simp⟩,Iff.rfl⟩

/-- A form that explicitly doubles its condition cannot on its own
identify which interpretation the drafter requires. -/
theorem form_not_diagnostic (v : Interpretation) (h : speaker v = some «rabbi-meir») :
    (∀ r, effective v .doubled r ↔ effective .literal .doubled r) ∧
    ∃ w r, effective v w r ∧ ¬ effective .literal w r := by
  cases v <;> simp [speaker,effective] at *

end Talmud.ContractConditions

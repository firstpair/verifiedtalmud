import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 2:8:1–6.
MODEL: Preserve the wording of the printed Mishnah and the conflicting
quotation in the Halakhah. The account of the neighbor is an alternative
to the other explanations. Keep prior preparation separate from approval
of grinding on the festival.
-/

namespace Talmud.PepperMills
open Catalog

/-- 'small' refers to the teeth. The printed final sentence allows
    precisely the small teeth. The quotation allows neither. -/
abbrev sageText (printed small : Bool) : Prop :=
  printed = true ∧ small = true

abbrev yehuda (speaker : Person) (small : Bool) : Prop :=
  speaker = «rabbi-yehudah-b-ilai» ∧ small = false

theorem exactDisagreement (v s : Bool) :
    (¬ (sageText v s ↔ yehuda «rabbi-yehudah-b-ilai» s)) ↔
      v = true ∨ s = false := by
  cases v <;> cases s <;> decide

theorem robustRefusal (s : Bool) :
    (∀ v, ¬ sageText v s) ↔ yehuda «rabbi-yehudah-b-ilai» s := by
  cases s <;> decide

/-- Distinguish two reasons for avoiding an implement. In this model
    bristles of the two sizes raise the different stated objections. -/
abbrev riskPolicy (bruising pulling small : Bool) : Prop :=
  (small = true → bruising = false) ∧ (small = false → pulling = false)

theorem reconstructReasons (b p : Bool) :
    (∀ s, riskPolicy b p s ↔ yehuda «rabbi-yehudah-b-ilai» s) ↔
    b = true ∧ p = false := by
  cases b <;> cases p <;> decide

theorem quotationOnly (v : Bool) :
    (∀ s, sageText v s ↔ riskPolicy true true s) ↔ v = false := by
  cases v <;> decide

/-- In the neighbor reading the ability to object is material. -/
def omission (speaker resident : Person) (able objected : Prop) : Prop :=
  speaker = «rebbi-qiris-from-irma» ∧ resident = «rabbi-elazar-b-azaryah» ∧
  able ∧ ¬ objected

theorem silenceInsufficient (objected : Prop) :
    ¬ ∀ able : Prop, omission «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah»
      able objected := by
  intro h
  exact (h False).2.2.1

theorem noAttribution (able objected : Prop) :
    ¬ omission «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» able objected ↔
    (able → objected) := by
  simp [omission]

/-- Restrict to grinding with the mill in the narrative. -/
def served (house : Person) (earlier acceptsGrinding : Prop) : Prop :=
  house = «rabban-gamliel» ∧ (earlier ∨ acceptsGrinding)

theorem precedent (earlier : Prop) :
    (∀ accepts, served «rabban-gamliel» earlier accepts → accepts) ↔ ¬ earlier := by
  constructor
  · intro h e
    exact h False ⟨rfl,Or.inl e⟩
  · exact fun h _ a => a.2.resolve_left h

theorem priorPreparation :
    served «rabban-gamliel» True False ∧ served «rabban-gamliel» True True := by
  exact ⟨⟨rfl,Or.inl trivial⟩,⟨rfl,Or.inl trivial⟩⟩

end Talmud.PepperMills

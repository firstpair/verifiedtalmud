import VerifiedTalmud.Catalog

namespace Talmud.ClosingPrayer
open Catalog
set_option autoImplicit false

/-! Yoma 87b:9–14. Distinguish the form of Ne'ila,
the position of confession, and a possible second obligation.
The final question is disputed, as the continuation at 88a makes clear. -/
inductive View where | additional | confession
def source : View → Person
  | .additional => «rav»
  | .confession => «shmuel-(amora)»

def blessings : View → Nat | .additional => 7 | .confession => 0

inductive Ending where | required | optional
def attributed : Ending → Option Person
  | .required => some «rabbi-meir»
  | .optional => none

def agrees (v : View) (e : Ending) (concludes : Prop) :=
  blessings v = 7 ∧ (e = .required → concludes)

theorem refutation (v : View) :
    (∃ e c, agrees v e c) ↔ source v = «rav» := by
  constructor
  · rintro ⟨e,c,n,_⟩
    cases v <;> simp [blessings,source] at *
  · intro h
    cases v <;> simp [source,«rav»,«shmuel-(amora)»] at h
    exact ⟨.optional,False,rfl,by simp⟩

theorem omission (v : View) (e : Ending) :
    agrees v e False ↔ source v ≠ «shmuel-(amora)» ∧ attributed e ≠ some «rabbi-meir» := by
  cases v <;> cases e <;> simp [source,attributed,agrees,blessings,«rav»,«shmuel-(amora)»]

theorem praised_example (v : View) (h : source v = «rav») :
    (∀ e, agrees v e True) ∧ ¬ (∀ e, agrees v e False) := by
  cases v <;> simp [source,«rav»,«shmuel-(amora)»] at h
  exact ⟨fun _ => ⟨rfl,fun _ => trivial⟩, fun k => (k .required).2 rfl⟩

/-- Distinct settings in the account of the confession. -/
inductive Setting where | leader | individual
def testimony : Setting → Person
  | .leader => «rava»
  | .individual => «rav-huna-b-rav-natan»

def placement (s : Setting) (withinPrayer : Prop) :=
  (s = .leader ↔ withinPrayer)

theorem no_common_placement (a b : Setting)
    (x : testimony a = «rava») (y : testimony b = «rav-huna-b-rav-natan») :
    ¬ ∃ c, placement a c ∧ placement b c := by
  cases a <;> cases b <;>
    simp [testimony,«rava»,«rav-huna-b-rav-natan»,placement] at *

def outstanding (mandatory counts completed : Prop) :=
  mandatory ∧ ¬ (counts ∧ completed)

theorem exemption_matters (mandatory completed : Prop) :
    (¬ (outstanding mandatory True completed ↔ outstanding mandatory False completed)) ↔
      mandatory ∧ completed := by
  unfold outstanding
  grind

theorem absence_ambiguous (completed : Prop) :
    (∀ mandatory, ¬ outstanding mandatory True completed) ↔ completed := by
  constructor
  · intro h
    simpa [outstanding] using h True
  · intro h m
    simp [outstanding,h]

end Talmud.ClosingPrayer

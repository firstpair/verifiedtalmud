import VerifiedTalmud.Catalog
/-! Kiddushin 31a:14–31b:4 and Jerusalem Kiddushin 1:7:7–10.
Use witnesses, not universal rules. A good outcome while grinding
and a bad one while dining do not decide any other case. -/
namespace Talmud.ParentalService
open Catalog

def permits (advisor child : Person) (fromFather : Bool) :=
  advisor = «abaye» ∧ child = «rav-yaakov-bar-avuh» ∧ fromFather = false

def fits (rule : Bool → Bool) :=
  ∀ f, rule f = true ↔ permits «abaye» «rav-yaakov-bar-avuh» f

theorem distinction (rule : Bool → Bool) :
    fits rule ↔ rule true = false ∧ rule false = true := by
  simp [fits,permits,Bool.forall_bool,and_comm]

theorem no_uniform (x : Bool) :
    ¬ (∀ f, x = true ↔ permits «abaye» «rav-yaakov-bar-avuh» f) := by
  intro h
  have := (distinction (fun _ => x)).mp h
  simp_all

theorem agreement (x y : Bool → Bool) (a : fits x) (b : fits y) : x = y := by
  funext f
  have e := (a f).trans (b f).symm
  cases h : x f <;> cases k : y f <;> simp_all

-- Two different directions in which service is rendered.
def incident (child : Person) (receives : Bool) :=
  (child = «rabbi-tarfon» ∧ receives = false) ∨
  (child = «rabbi-yishmael-b-elisha» ∧ receives)

theorem opposite (x y : Bool) :
    (incident «rabbi-tarfon» x ∧ incident «rabbi-yishmael-b-elisha» y) ↔
    x = false ∧ y = true := by
  simp [incident,show «rabbi-tarfon» ≠ «rabbi-yishmael-b-elisha» by decide,
    show «rabbi-yishmael-b-elisha» ≠ «rabbi-tarfon» by decide]

theorem not_only_giving :
    ∃ r, incident «rabbi-yishmael-b-elisha» r ∧
      permits «abaye» «rav-yaakov-bar-avuh» false ∧ ¬ incident «rabbi-tarfon» r :=
  ⟨true,.inr ⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by unfold incident; decide⟩

def pair (teacher : Person) (outcome : Bool → Bool → Prop) :=
  teacher = «avimi-b-abbahu» ∧ outcome true false ∧ outcome false true

theorem no_guarantee (o : Bool → Bool → Prop) (h : pair «avimi-b-abbahu» o) :
    ¬ (∀ meal result, o meal result → meal = result) := by
  intro k
  exact Bool.noConfusion (k _ _ h.2.1)

theorem no_reversal (o : Bool → Bool → Prop) (h : pair «avimi-b-abbahu» o) :
    (∀ meal result, o meal result ↔ meal ≠ result) ↔
    ¬ o true true ∧ ¬ o false false := by
  have a := h.2.1
  have b := h.2.2
  simp [Bool.forall_bool,a,b,and_comm]

theorem open_cases (p q : Prop) :
    ∃ o, pair «avimi-b-abbahu» o ∧ (o true true ↔ p) ∧ (o false false ↔ q) := by
  refine ⟨fun meal result => meal ≠ result ∨ (if meal then p else q), ?_⟩
  simp [pair]

-- One extension of the two examples labels the insults and the protective
-- substitution. Other combinations of act and manner are unconstrained.
theorem manner (judge : Bool → Prop) :
    (pair «avimi-b-abbahu» (fun meal good => (good = true ↔ judge (!meal)))) ↔
      ¬ judge false ∧ judge true := by simp [pair]
end Talmud.ParentalService

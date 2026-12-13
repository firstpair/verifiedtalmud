import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:2:4. Jacob of Kefar Hanan transmits the dew promise.
MODEL: stages represent the theological examples in the text.
No prediction about rainfall or individual weather observations.
-/
namespace Talmud.DewPromise
open Catalog

variable {α : Type}
def pledge (teacher recipient : Person) (dew : α → Prop) :=
  teacher = «rebbi-jacob-from-kefar-hanan» ∧ recipient = «abraham» ∧ ∀ x, dew x

def rainCycle (speaker : Person) (rain : α → Prop) (a b : α) :=
  speaker = «rabbi-shmuel-b-nahmani» ∧ ¬rain a ∧ rain b

theorem noCommonRule (d r : α → Prop) (a b : α)
    (h : pledge «rebbi-jacob-from-kefar-hanan» «abraham» d)
    (e : rainCycle «rabbi-shmuel-b-nahmani» r a b) :
    ¬∃ f : Prop → Prop, ∀ x, f (d x) ↔ r x := by
  rintro ⟨f,p⟩
  have eq := propext (iff_of_true (h.2.2 b) (h.2.2 a))
  have t := (p b).mpr e.2.2
  rw [eq] at t
  exact e.2.1 ((p a).mp t)

theorem distinctStages {β : Type} (classify : α → β) (a b : α) :
    (∃ r : β → Prop, rainCycle «rabbi-shmuel-b-nahmani» (fun x => r (classify x)) a b) ↔
      classify a ≠ classify b := by
  constructor
  · rintro ⟨r,h⟩ eq
    exact h.2.1 (Eq.mpr (congrArg r eq) h.2.2)
  · intro h
    exact ⟨(· = classify b),⟨rfl,h,rfl⟩⟩

theorem agreement (d r : α → Prop)
    (h : pledge «rebbi-jacob-from-kefar-hanan» «abraham» d) :
    (∀ x, d x ↔ r x) ↔ ∀ x, r x := by
  simp [h.2.2]

end Talmud.DewPromise

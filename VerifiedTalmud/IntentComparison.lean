import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:8:2. Simeon's argument contrasts unknowing property with deliberate influence. Eleazar illustrates the loss of possessions in the case of Lot.
MODEL: compare consequences only as an abstract ordering. A move from a case to a general rule requires separate premises.
-/
namespace Talmud.IntentComparison
open Catalog

def cited (v who : Person) (stayed lost : Prop) :=
  v = «rabbi-elazar-b-pedat» ∧ who = «lot» ∧ stayed ∧ lost

def monotonicity (v : Person) (loss : Bool → Prop) :=
  v = «shimon-bar-yochai» ∧ (loss false → loss true)

theorem conditional (stayed : Prop) (loss : Bool → Prop)
    (a : cited «rabbi-elazar-b-pedat» «lot» stayed (loss false))
    (h : monotonicity «shimon-bar-yochai» loss) :
    ∀ intent, loss intent := by
  intro i
  cases i
  · exact a.2.2.2
  · exact h.2 a.2.2.2

theorem independent (stayed : Prop) (loss : Bool → Prop)
    (a : cited «rabbi-elazar-b-pedat» «lot» stayed (loss false)) :
    ∃ weaker : Bool → Prop, cited «rabbi-elazar-b-pedat» «lot» stayed (weaker false) ∧
      ¬monotonicity «shimon-bar-yochai» weaker ∧
      ∃ stronger : Bool → Prop, cited «rabbi-elazar-b-pedat» «lot» stayed (stronger false) ∧
       monotonicity «shimon-bar-yochai» stronger := by
  refine ⟨fun i : Bool => i=false, ⟨rfl,rfl,a.2.2.1,rfl⟩, ?_,
    fun _ : Bool => True, ⟨rfl,rfl,a.2.2.1,trivial⟩,rfl, id⟩
  simp [monotonicity]

theorem oneExample :
    ∃ stayed loss : Person → Prop, cited «rabbi-elazar-b-pedat» «lot» (stayed «lot») (loss «lot») ∧
      ¬ (∀ p, stayed p → loss p) := by
  refine ⟨fun _ => True,fun p => p = «lot»,by simp [cited],?_⟩
  intro h
  have := h «rabbi-elazar-b-pedat» trivial
  exact (by decide : «rabbi-elazar-b-pedat» ≠ «lot») this

end Talmud.IntentComparison

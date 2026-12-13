import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 12b:2. Yose reports that a substitute did not serve in either rank once the former incumbent returned. The two reasons given are enmity and no demotion.
MODEL: Compare these barriers independently. Eligibility means only that the indicated obstacle is absent, not appointment or exemption from other obligations.
-/
namespace Talmud.FormerPriest
open Catalog

inductive Rank where
  | high | ordinary

def available (v : Person) (enmity demotion : Prop) : Rank → Prop
  | .high => v = «rabbi-yose-b-chalafta» ∧ ¬ enmity
  | .ordinary => v = «rabbi-yose-b-chalafta» ∧ ¬ demotion

theorem blocked (e d : Prop) :
    (∀ r, ¬ available «rabbi-yose-b-chalafta» e d r) ↔ e ∧ d := by
  constructor
  · intro h
    have a := h .high
    have b := h .ordinary
    simp [available] at a b
    exact ⟨a,b⟩
  · intro h r
    cases r <;> simp [available,h.1,h.2]

theorem onlyOne (e d : Prop) :
    (available «rabbi-yose-b-chalafta» e d .high ∧ ¬ available «rabbi-yose-b-chalafta» e d .ordinary)
    ↔ ¬ e ∧ d := by
  simp [available]

theorem independent :
    (∃ e d, available «rabbi-yose-b-chalafta» e d .high ∧ ¬ available «rabbi-yose-b-chalafta» e d .ordinary) ∧
    (∃ e d, available «rabbi-yose-b-chalafta» e d .ordinary ∧ ¬ available «rabbi-yose-b-chalafta» e d .high) := by
  exact ⟨⟨False,True,by simp [available]⟩,⟨True,False,by simp [available]⟩⟩

end Talmud.FormerPriest

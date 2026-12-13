import VerifiedTalmud.Catalog
import VerifiedTalmud.TempleSong

/-!
SOURCE: Zevachim 89a:7. Abaye reads the frequency clause beyond the morning offering.
MODEL: Compare universal precedence with a weaker requirement placing the daily service first.
-/
namespace Talmud.FrequencyExtension
open Catalog

open TempleSong

def priority (v : Person) (y : Year) (f : Nat → Nat) :=
  ∀ a b, Service y a → Service y b → b < a →
    (v = «abaye» ∨ a = y.daily) → f a < f b

theorem spanBound (y : Year) (f : Nat → Nat) (h : priority «abaye» y f) :
    f y.daily + 3 ≤ f y.newYear := by
  exact four_slots y ⟨f,fun a b ha hb hlt => h a b ha hb hlt (Or.inl rfl)⟩

theorem dailyInsufficient (y : Year) :
    ∃ f, (∀ a, a < y.daily → f y.daily < f a) ∧ ¬ priority «abaye» y f := by
  refine ⟨fun a => if a = y.daily then 0 else 1, ?_, ?_⟩
  · intro a ha; simp [Nat.ne_of_lt ha]
  · intro h
    have e := spanBound y _ h
    split at e <;> try split at e
    all_goals omega

theorem exactSpan (y : Year) (f : Nat → Nat) (h : priority «abaye» y f)
    (tight : f y.newYear = f y.daily + 3) :
    f y.sabbath = f y.daily + 1 ∧ f y.newMoon = f y.daily + 2 := by
  have h₁ := h y.daily y.sabbath (by simp [Service]) (by simp [Service]) y.ds (Or.inl rfl)
  have h₂ := h y.sabbath y.newMoon (by simp [Service]) (by simp [Service]) y.sm (Or.inl rfl)
  have h₃ := h y.newMoon y.newYear (by simp [Service]) (by simp [Service]) y.my (Or.inl rfl)
  omega

end Talmud.FrequencyExtension

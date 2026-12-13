import VerifiedTalmud.Catalog

namespace Talmud.DelayedSprouting
open Catalog
set_option autoImplicit false

/-! Times are ordered instants within or across days. The sixth-day
observation precedes Adam's prayer. Rain and sprouting may share a date. -/
structure History where
  ready : Nat
  observed : Nat
  prayer : Person → Nat
  rain : Nat
  sprout : Nat

def stages (h : History) (p : Person) :=
  h.ready < h.observed ∧ h.observed < h.prayer p ∧
  h.prayer p ≤ h.rain ∧ h.rain ≤ h.sprout

theorem different_events (h : History) (k : stages h «adam») :
    h.ready < h.observed ∧ h.observed < h.sprout ∧
      h.prayer «adam» ≤ h.sprout := by
  unfold stages at k
  omega

theorem compatible_dates (a b c : Nat) :
    (∃ h, stages h «adam» ∧ h.ready = a ∧ h.observed = b ∧ h.sprout = c) ↔
      a < b ∧ b < c := by
  constructor
  · rintro ⟨h,k,rfl,rfl,rfl⟩
    exact ⟨k.1,(different_events _ k).2.1⟩
  · rintro ⟨x,y⟩
    exact ⟨⟨a,b,fun _ => c,c,c⟩,⟨x,y,Nat.le_refl _,Nat.le_refl _⟩,rfl,rfl,rfl⟩

theorem delay_unfixed (a b n : Nat) (h : a < b) :
    ∃ h, stages h «adam» ∧ h.rain = h.prayer «adam» + n ∧ h.ready = a ∧
      h.observed = b := by
  exact ⟨⟨a,b,fun _ => b+1,b+1+n,b+1+n⟩, by simp [stages,h]⟩

theorem unique_prayer_slot (h : History) (k : stages h «adam»)
    (g : h.sprout = h.observed + 1) :
    h.prayer «adam» = h.sprout ∧ h.rain = h.sprout := by
  unfold stages at k
  omega

end Talmud.DelayedSprouting

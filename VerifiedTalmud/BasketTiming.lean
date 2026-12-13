import VerifiedTalmud.Catalog

namespace Talmud.BasketTiming
open Catalog
set_option autoImplicit false

/-! SOURCE 4a:21 continuing at 4b:1, unresolved variants.
MODEL arbitrary durations for the five features, no assigned effects. -/
structure Case where
  adheres : Bool
  newBasket : Bool
  hot : Bool
  wheat : Bool
  soft : Bool

def meets (who : Person) (duration : Case → Nat) (c : Case) (elapsed : Nat) :=
  who = «peleimu» ∧ duration c ≤ elapsed

def uncertain (d : Case → Nat) (elapsed : Nat) :=
  ∃ a b, meets «peleimu» d a elapsed ∧ ¬meets «peleimu» d b elapsed

theorem interval (d : Case → Nat) (a b : Case) (n : Nat) :
    (meets «peleimu» d a n ∧ ¬meets «peleimu» d b n) ↔
      d a ≤ n ∧ n < d b := by
  simp [meets]

theorem ambiguity_possible (d : Case → Nat) :
    (∃ n, uncertain d n) ↔ ∃ a b, d a < d b := by
  constructor
  · rintro ⟨n,a,b,h⟩
    have k := (interval d a b n).mp h
    exact ⟨a,b,by omega⟩
  · rintro ⟨a,b,h⟩
    exact ⟨d a,a,b,(interval _ _ _ _).mpr ⟨Nat.le_refl _,h⟩⟩

theorem no_resolution (n : Nat) :
    ∃ d : Case → Nat, uncertain d n ∧
      ∀ a b, a.adheres = b.adheres → d a = d b := by
  refine ⟨fun a => if a.adheres then n+1 else n, ?_, ?_⟩
  · exact ⟨⟨false,false,false,false,false⟩,⟨true,false,false,false,false⟩,
      by simp [meets]⟩
  · intro a b e
    simp [e]

theorem robust_after (d : Case → Nat) (n m : Nat) (h : n ≤ m)
    (k : ∀ c, meets «peleimu» d c n) : ∀ c, meets «peleimu» d c m := by
  exact fun c => ⟨rfl,Nat.le_trans (k c).2 h⟩

end Talmud.BasketTiming

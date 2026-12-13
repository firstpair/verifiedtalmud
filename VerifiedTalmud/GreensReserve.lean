import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:3:1–3.
MODEL: Units of reserve are interchangeable and have a common expiry.
Separate the expiry question from the analogy to lower-quality food.
Do not extrapolate the carrot case to places that discard the leaves.
-/

namespace Talmud.GreensReserve
open Catalog

def available (speaker owner : Person) (eaten : Bool) (greens need : Nat) : Prop :=
  speaker = «rabbi-yochanan-b-napacha» ∧ owner = «gamliel-the-twin» ∧
  eaten = true ∧ need ≤ greens

theorem minimum (b : Bool) (g n k : Nat) :
    available «rabbi-yochanan-b-napacha» «gamliel-the-twin» b (g+k) n ↔
    b = true ∧ n-g ≤ k := by
  simp [available]
  omega

theorem noQuantity (b : Bool) (n : Nat) :
    (∃ g, available «rabbi-yochanan-b-napacha» «gamliel-the-twin» b g n) ↔ b = true := by
  exact ⟨fun ⟨_,_,_,h,_⟩ => h,fun h => ⟨n,rfl,rfl,h,Nat.le_refl _⟩⟩

theorem successive (g x y : Nat) (h : available «rabbi-yochanan-b-napacha» «gamliel-the-twin» true g x) :
    available «rabbi-yochanan-b-napacha» «gamliel-the-twin» true (g-x) y ↔
    available «rabbi-yochanan-b-napacha» «gamliel-the-twin» true g (x+y) := by
  simp [available] at h ⊢
  omega

def usable (expires time stock amount : Nat) := time < expires ∧ amount ≤ stock

theorem expiryDifference (human dog t stock n : Nat) :
    (usable dog t stock n ∧ ¬ usable human t stock n) ↔
    human ≤ t ∧ t < dog ∧ n ≤ stock := by
  unfold usable
  omega

theorem reserveBound (expiry stock n : Nat) :
    (∀ i, i < n → usable expiry i (stock-i) 1) ↔ n ≤ min expiry stock := by
  unfold usable
  constructor
  · intro h
    by_cases e : n = 0
    · omega
    have := h (n-1) (by omega)
    omega
  · intro h i e
    omega

end Talmud.GreensReserve

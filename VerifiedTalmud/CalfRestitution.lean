import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 9:2:1–2. Keep return of an animal separate from the later
sale case. Following note 30, the multiple is a theft case despite גזל.
MODEL: original and subsequent prices are independent whole currency units.
-/

namespace Talmud.CalfRestitution
open Catalog

def mayReturn (sage : Person) (matured : Prop) :=
  (sage = «rav-huna» ∧ ¬matured) ∨ sage = «shmuel-(amora)»

theorem disagreement (growth : Prop) :
    (mayReturn «shmuel-(amora)» growth ∧ ¬mayReturn «rav-huna» growth) ↔ growth := by
  simp [mayReturn, «shmuel-(amora)», «rav-huna»]

def multiple (sage : Person) (initial paid : Nat) :=
  sage = «karna» ∧ (paid = 4*initial ∨ paid = 5*initial)

theorem paymentRange (c p : Nat) (h : multiple «karna» c p) :
    4*c ≤ p ∧ p ≤ 5*c ∧ (p - 4*c = 0 ∨ p - 4*c = c) := by
  unfold multiple at h
  omega

theorem valuationCollision (c b : Nat) (rise : c < b) :
    (∃ p, multiple «karna» c p ∧ multiple «karna» b p) ↔ 5*c = 4*b := by
  constructor
  · rintro ⟨p, ⟨_, a⟩, ⟨_, z⟩⟩
    omega
  · intro eq
    exact ⟨5*c, ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inl eq⟩⟩

theorem ambiguityFamily (p : Nat) :
    (∃ c b, c < b ∧ multiple «karna» c p ∧ multiple «karna» b p) ↔
    ∃ n : Nat, 0 < n ∧ p = 20*n := by
  constructor
  · rintro ⟨c,b,_,⟨_,_⟩,⟨_,_⟩⟩
    exact ⟨b-c, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨4*n, 5*n, by omega, ⟨rfl, Or.inr (by omega)⟩, ⟨rfl, Or.inl (by omega)⟩⟩

end Talmud.CalfRestitution

import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 24a:6. Yosei of Yokrat’s donkey returns only with the correct hire and no added sandals.
MODEL: Isolate the two reported obstacles. Money and other property cannot compensate for one another.
-/
namespace Talmud.YokratHire
open Catalog

def returns (owner : Person) (fee cash extra : Nat) :=
  owner=«rabbi-yose-from-yokrat» ∧ cash=fee ∧ extra=0

theorem adjustment (f c e : Nat) :
    (∃ a, returns «rabbi-yose-from-yokrat» f (c+a) e) ↔ c≤f ∧ e=0 := by
  simp [returns]
  intro _
  constructor
  · rintro ⟨a,h⟩; omega
  · intro h; exact ⟨f-c,by omega⟩

theorem totalInsufficient (f : Nat) (hf : 0<f) (p : Nat → Prop) :
    ¬ ∀ c e, returns «rabbi-yose-from-yokrat» f c e ↔ p (c+e) := by
  intro h
  have a := h f 0
  have b := h (f-1) 1
  rw [show f-1+1=f by omega] at b
  simp [returns] at *
  contradiction

end Talmud.YokratHire

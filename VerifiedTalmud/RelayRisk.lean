import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 97b:3-4. Rabbi Shimon prefers passing phylacteries to a companion because one carrier might forget a stop.
MODEL: Test the stated risk of an accidental uninterrupted leg of four cubits. Integral cubits, one missed stop, two positive legs, no assessment of publicity or probability.
-/
namespace Talmud.RelayRisk
open Catalog

def exposed (v : Person) (a b : Nat) :=
  v=«shimon-bar-yochai» ∧ 0<a ∧ a<4 ∧ 0<b ∧ b<4 ∧ 4≤a+b

theorem span (n : Nat) :
    (∃ a b, exposed «shimon-bar-yochai» a b ∧ a+b=n) ↔ 4≤n ∧ n≤6 := by
  constructor
  · rintro ⟨a,b,h,k⟩; unfold exposed at h; omega
  · intro k; exact ⟨3,n-3,by simp [exposed]; omega⟩

theorem split (a b : Nat) (h : exposed «shimon-bar-yochai» a b) :
    2≤max a b ∧ (max a b≤2 ↔ a=2 ∧ b=2) := by
  unfold exposed at h; omega

end Talmud.RelayRisk

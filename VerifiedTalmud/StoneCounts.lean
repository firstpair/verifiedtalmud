import VerifiedTalmud.Catalog

namespace Talmud.StoneCounts
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:4:10.
MODELING: Use Johanan’s distinction between one stone and several. Compare a one-stone sufficiency test with the reported all-stones condition without deciding the challenge from the baraita. -/

def altar (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ n>1

theorem partialCount (n : Nat) : altar «rabbi-yochanan-b-napacha» n ↔ ∃ k : Nat, 0<k ∧ k<n := by
  unfold altar
  constructor
  · intro h; exact ⟨1,by decide,h.2⟩
  · rintro ⟨k,h,g⟩; grind

theorem single (n k : Nat) (h : ¬altar «rabbi-yochanan-b-napacha» n) (u : 0<k) (t : k≤n) : k=n := by
  unfold altar at *
  grind

end Talmud.StoneCounts

import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 62a:1-3. Ḥama bar Ḥanina tells his attendant the majority rule despite the earlier story of personal abstention.
MODEL: Count implements put away and still in use separately. The arithmetic concerns the stated permission, without inferring individual willingness to eat.
-/
namespace Talmud.HarvestMajority
open Catalog

def released (v : Person) (stored active : Nat) :=
  v=«rabbi-hama-b-r-hanina» ∧ stored+active<2*stored

theorem shift (s a k : Nat) (h : k≤a) (q : s≤a) :
    released «rabbi-hama-b-r-hanina» (s+k) (a-k) ↔ (a-s)/2<k := by
  simp [released]; omega

theorem pool (s a t b : Nat) (h : released «rabbi-hama-b-r-hanina» s a) (k : b≥t) :
    released «rabbi-hama-b-r-hanina» (s+t) (a+b) ↔ b-t<s-a := by
  simp [released] at *; omega

end Talmud.HarvestMajority

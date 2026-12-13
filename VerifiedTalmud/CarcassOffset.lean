import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 11a:5-7. Rava answers Abaye by considering unchanged value after retrieval.
MODEL: Assume a fixed loss estimate less the salvage credit, capped at zero. Exclude the cost of retrieval itself from that credit.
-/
namespace Talmud.CarcassOffset
open Catalog

def net (v : Person) (loss salvage : Nat) :=
  if v=«rava» then loss-salvage else loss

theorem gain (d a b : Nat) (h : a≤b) :
    net «rava» d a-net «rava» d b=min (b-a) (d-a) := by
  simp [net]; omega

theorem noGain (d a b : Nat) (h : a<d) (_k : a≤b) :
    net «rava» d a=net «rava» d b ↔ a=b := by
  simp [net]; omega

end Talmud.CarcassOffset

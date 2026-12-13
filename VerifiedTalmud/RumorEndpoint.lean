import VerifiedTalmud.Catalog

namespace Talmud.RumorEndpoint
open Catalog
set_option autoImplicit false

def unresolved (speaker : Person) (identified links : Nat) (abroad : Prop) :=
  speaker = «rav» ∧ 0 < links ∧ links ≤ identified ∧ abroad

def testimony (identified links : Nat) (witnesses : Prop) :=
  links ≤ identified ∧ witnesses

theorem distinguish (i n : Nat) (abroad witnesses : Prop)
    (h : unresolved «rav» i n abroad) (x : abroad → ¬witnesses) :
    ¬testimony i n witnesses ∧ ¬unresolved «rav» i (i+1) abroad := by
  unfold unresolved testimony at *
  grind

theorem frontier (i n : Nat) (abroad : Prop) :
    (unresolved «rav» i n abroad ∧ ¬unresolved «rav» i (n+1) abroad) ↔
    0 < n ∧ n = i ∧ abroad := by
  unfold unresolved at *
  grind

end Talmud.RumorEndpoint

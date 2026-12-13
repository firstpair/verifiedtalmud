import VerifiedTalmud.Catalog
/-! SOURCE Gittin 48a:14–15. Rav Yosef tests Yoḥanan’s two positions against eligibility for first fruits. MODELING Record whether each generation has a division treated as a purchase. No converse about all other qualifications. -/
namespace Talmud.InheritedParcel
open Catalog

def intact (path : List Nat) := ∀ n ∈ path, n = 1
def passes (speaker : Person) (fruitRight : Prop) (path : List Nat) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ (fruitRight ∨ intact path)
theorem concatenate (a b : List Nat) (r : Prop) :
    passes «rabbi-yochanan-b-napacha» r (a ++ b) ↔ passes «rabbi-yochanan-b-napacha» r a ∧ passes «rabbi-yochanan-b-napacha» r b := by
  simp [passes,intact,List.mem_append]
  grind
theorem recover (a : List Nat) (r : Prop) (h : passes «rabbi-yochanan-b-napacha» r a)
    (n : Nat) (divided : n ∈ a) (many : 1 < n) : r := by
  rcases h.2 with yes|no
  · exact yes
  · have := no n divided
    omega
theorem persists (a b : List Nat) (n : Nat) (many : 1 < n) :
    ¬passes «rabbi-yochanan-b-napacha» False (a ++ n :: b) :=
  fun h => recover _ _ h n (by simp) many
theorem onlyChain (a : List Nat) : passes «rabbi-yochanan-b-napacha» False a ↔ intact a := by simp [passes]

end Talmud.InheritedParcel

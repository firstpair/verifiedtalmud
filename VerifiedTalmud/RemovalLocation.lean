import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Sheviit 6:4:6. DISPUTE Removal locally versus bringing produce back. MODELING Distinguish a disposal site from the history of moving the produce after export. -/
namespace Talmud.RemovalLocation
open Catalog

def localRule (p : Person) (here final : Nat) := p = «shimon-bar-yochai» ∧ final = here
def returnRule (p : Person) (land final : Nat) := p = «rabbi-shimon-b-elazar» ∧ final = land
def stay (p : Person) (here : Nat) (path : List Nat) := p = «rabbi-ila-jerusalem» ∧ ∀ x ∈ path, x = here
theorem incompatible (a b : Nat) :
    (∃ c, localRule «shimon-bar-yochai» a c ∧ returnRule «rabbi-shimon-b-elazar» b c) ↔ a = b := by
  simp [localRule,returnRule]
theorem itinerary (a b : Nat) (xs : List Nat) (h : stay «rabbi-ila-jerusalem» a (xs ++ [b])) :
    localRule «shimon-bar-yochai» a b := ⟨rfl,h.2 b (by simp)⟩
theorem detour (a b : Nat) (d : a ≠ b) :
    localRule «shimon-bar-yochai» a a ∧ ¬stay «rabbi-ila-jerusalem» a [b,a] :=
  ⟨⟨rfl,rfl⟩,fun h => d (h.2 b (by simp)).symm⟩

end Talmud.RemovalLocation

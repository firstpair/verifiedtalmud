import VerifiedTalmud.Catalog
/-! SOURCE Yoma 52b:1–6. The answer to the objection based on identifying the speakers restricts “five” to Torah. MODELING Partition examples into Torah and Prophets only. -/
namespace Talmud.PropheticAmbiguity
open Catalog

def claim (p : Person) (torah : Nat) := p = «issi-b-yehudah» ∧ torah = 5
theorem excess (n k : Nat) (h : claim «issi-b-yehudah» n) :
    5 < n + k ↔ 0 < k := by rw [h.2]; omega
theorem impossible (n k : Nat) (h : claim «issi-b-yehudah» n) (p : 0 < k) : n+k ≠ 5 :=
  Nat.ne_of_gt ((excess n k h).mpr p)
theorem compatible : ∃ n k : Nat, claim «issi-b-yehudah» n ∧ 0 < k ∧ n + k = 6 :=
  ⟨5,1,⟨rfl,rfl⟩,by decide,rfl⟩

end Talmud.PropheticAmbiguity

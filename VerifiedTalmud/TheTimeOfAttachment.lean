import VerifiedTalmud.Catalog
/-! 63b:21. The reply places the evidence after attachment to worship had developed. The earlier and later observations need not describe the same motivation. A later instance of genuine attachment by itself cannot establish that it was present at the beginning. -/
namespace Talmud.TheTimeOfAttachment
open Catalog

def words : List String := ["בתר", "דאביקו", "ביה"]

abbrev attached815 (onset observation : Nat) := onset ≤ observation

theorem textualCase (initial onset later : Nat) :
    ((words.drop 0).take 3 = ["בתר", "דאביקו", "ביה"]) ∧
    (initial < onset → onset ≤ later → ¬ attached815 onset initial ∧ attached815 onset later) := by
  refine ⟨by decide, ?_⟩
  unfold attached815
  omega

theorem consequence (a t b : Nat) :
    ((words.drop 0).take 3 = ["בתר", "דאביקו", "ביה"]) ∧
    ((¬ attached815 t a ∧ attached815 t b) ↔ a < t ∧ t ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold attached815
  omega

end Talmud.TheTimeOfAttachment

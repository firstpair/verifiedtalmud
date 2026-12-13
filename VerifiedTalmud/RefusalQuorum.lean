import VerifiedTalmud.Catalog
/-! 101b:8–9. OBJECTION Compare the two rulings attributed to Rav Naḥman with the common three-person minimum proposed by analogy. -/
namespace Talmud.RefusalQuorum
open Catalog

def threshold (p : Person) (refusal : Bool) : Nat :=
  if p = «rav-nachman-b-yaakov» ∧ refusal then 2 else 3

theorem different (n : Nat) :
    (threshold «rav-nachman-b-yaakov» true ≤ n ∧ n < threshold «rav-nachman-b-yaakov» false) ↔ n = 2 := by
  simp [threshold]; omega

theorem cannotUnify : ¬ ∃ n, ∀ r, threshold «rav-nachman-b-yaakov» r = n := by
  rintro ⟨n,h⟩
  exact (by decide : threshold «rav-nachman-b-yaakov» true ≠ threshold «rav-nachman-b-yaakov» false) ((h true).trans (h false).symm)

end Talmud.RefusalQuorum

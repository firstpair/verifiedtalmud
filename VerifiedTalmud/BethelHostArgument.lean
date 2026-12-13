import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:5:8. The inference about truthful hospitality depends on identifying the host as recipient of the prophetic word.
MODEL: Let h identify the host rather than the returning guest, and let a mark the proposed a fortiori transfer from the deceptive host. Test the stronger conclusion only by this route.
-/
namespace Talmud.BethelHostArgument
open Catalog

def test (h a t : Prop) := h → a → t

theorem criterion (h a : Prop) :
    (∀ t : Prop, test h a t → t) ↔ h ∧ a := by
  constructor
  · intro q
    specialize q False
    grind [test]
  · grind [test]

theorem boundary (h a : Prop) :
    (test h a False ∧ ¬test True a False) ↔ ¬h ∧ a := by
  simp [test] at * <;> grind

end Talmud.BethelHostArgument

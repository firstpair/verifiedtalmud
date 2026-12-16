import VerifiedTalmud.Catalog
/-! 45a:1. Read the speaker as Rabbi Zeira from the end of 44b. In this comparison he declines gifts and accepts the invitation as an honor to his hosts. Compare the two responses described on 44b. The stated benefit to the hosts accounts for a difference only in the invitation case. -/
namespace Talmud.HonorAndTheInvitationFromTheNasi
open Catalog

def words : List String := ["אתייקורי", "הוא", "דמתייקרו", "בי"]

abbrev accept163 (gift honorsHost : Bool) := !gift && honorsHost

theorem textualCase (h : Bool) :
    ((words.drop 0).take 4 = ["אתייקורי", "הוא", "דמתייקרו", "בי"]) ∧
    (accept163 true h = false ∧ accept163 false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g h : Bool) :
    ((words.drop 2).take 2 = ["דמתייקרו", "בי"]) ∧
    (accept163 g h ≠ false ↔ g = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases h <;> decide

end Talmud.HonorAndTheInvitationFromTheNasi

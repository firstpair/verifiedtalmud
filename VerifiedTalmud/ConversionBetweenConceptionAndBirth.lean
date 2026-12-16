import VerifiedTalmud.Catalog
/-! 58a:1. The mother converts strictly between conception and birth. The ordering records the two different statuses at those events. For this particular sequence the baraita recognizes maternal kinship and excludes paternal kinship. -/
namespace Talmud.ConversionBetweenConceptionAndBirth
open Catalog

def words : List String := ["שהיתה", "הורתו", "שלא", "בקדושה", "ולידתו", "בקדושה", "יש", "לו", "שאר", "האם", "ואין", "לו", "שאר", "האב"]

abbrev interval308 (conception conversion birth : Nat) := conception < conversion ∧ conversion < birth
abbrev kin308 (c x b : Nat) := if c < x ∧ x < b then some (true,false) else none

theorem textualCase (c x b : Nat) :
    ((words.drop 0).take 6 = ["שהיתה", "הורתו", "שלא", "בקדושה", "ולידתו", "בקדושה"]) ∧
    (interval308 c x b ↔ c + 1 ≤ x ∧ x + 1 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold interval308
  omega

theorem consequence  :
    ((words.drop 6).take 8 = ["יש", "לו", "שאר", "האם", "ואין", "לו", "שאר", "האב"]) ∧
    (∀ c x b, interval308 c x b → kin308 c x b = some (true,false)) := by
  refine ⟨by decide, ?_⟩
  intro c x b h; unfold interval308 at h; simp [kin308, h]

end Talmud.ConversionBetweenConceptionAndBirth

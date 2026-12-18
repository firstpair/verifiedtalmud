import VerifiedTalmud.Catalog
/-! 53a:6. In the objection, incomplete incense cannot by itself give the entry a valid purpose. Allow a separate purpose as a parameter without asserting that it exists in this case. Model only the logical separation of the two grounds. A case distinguishing them needs a valid basis for entry independently of the defective incense. -/
namespace Talmud.TheObjectionFromEntryWithoutPurpose
open Catalog

def words : List String := ["ותיפוק", "ליה", "דקא", "מעייל", "ביאה", "ריקנית"]

abbrev entry1544 (complete otherPurpose : Bool) := !(complete || otherPurpose)
abbrev separate1544 (complete otherPurpose burns : Bool) := !complete && burns && !entry1544 complete otherPurpose

theorem textualCase (c p : Bool) :
    ((words.drop 0).take 6 = ["ותיפוק", "ליה", "דקא", "מעייל", "ביאה", "ריקנית"]) ∧
    (entry1544 c p = true ↔ c = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (c p b : Bool) :
    ((words.drop 0).take 6 = ["ותיפוק", "ליה", "דקא", "מעייל", "ביאה", "ריקנית"]) ∧
    (separate1544 c p b = true ↔ c = false ∧ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> cases b <;> decide

end Talmud.TheObjectionFromEntryWithoutPurpose

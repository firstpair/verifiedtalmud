import VerifiedTalmud.Catalog
/-! 60b:17. The flag says whether the game was caught in another’s trap. Nets and snares. -/
namespace Talmud.NetsAndSnares
open Catalog

def words : List String := ["מצודות", "חיה", "ועופות", "ודגי'", "יש", "בהן", "וכו':", "באוזלי", "ואוהרי"]

abbrev robbery2519 (inHisTrap : Bool) : Bool := inHisTrap

theorem textualCase  :
    ((words.drop 0).take 6 = ["מצודות", "חיה", "ועופות", "ודגי'", "יש", "בהן"]) ∧
    (robbery2519 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["באוזלי", "ואוהרי"]) ∧
    (robbery2519 true = true ∧ robbery2519 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NetsAndSnares

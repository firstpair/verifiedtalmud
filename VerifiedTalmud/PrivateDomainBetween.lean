import VerifiedTalmud.Catalog
/-! 97b:13. Throws. Liable. -/
namespace Talmud.PrivateDomainBetween
open Catalog

def words : List String := ["תנו", "רבנן", "הזורק", "מרשות", "הרבים", "לרה\"ר", "ורשות", "היחיד", "באמצע", "ד'", "אמות", "חייב"]

abbrev liable4536 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["הזורק", "מרשות", "הרבים", "לרה\"ר", "ורשות", "היחיד", "באמצע"]) ∧
    (liable4536 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["ד'", "אמות", "חייב"]) ∧
    (liable4536 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrivateDomainBetween

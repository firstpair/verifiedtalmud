import VerifiedTalmud.Catalog
/-! 90a:14. Insult. Four hundred zuz. -/
namespace Talmud.FourHundredZuzForInsult
open Catalog

def words : List String := ["צרם", "באזנו", "תלש", "בשערו", "רקק", "והגיע", "בו", "רוקו", "העביר", "טליתו", "ממנו", "פרע", "ראש", "האשה", "בשוק", "נותן", "לו", "ארבע", "מאות", "זוז"]

abbrev zuz4923 : Nat := 400

theorem textualCase  :
    ((words.drop 11).take 4 = ["פרע", "ראש", "האשה", "בשוק"]) ∧
    (zuz4923 = 400) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["נותן", "לו", "ארבע", "מאות", "זוז"]) ∧
    (zuz4923 = 400) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourHundredZuzForInsult

import VerifiedTalmud.Catalog
/-! 132a:18. The flags say whether the owner is a priest or gentile and whether the partner excluded the gifts. Exempt as well. -/
namespace Talmud.SlaughteringForAPriest
open Catalog

def words : List String := ["השוחט", "לכהן", "ולעובד", "כוכבים", "פטור", "מן", "המתנות", "והמשתתף", "עמהן", "צריך", "שירשום", "ואם", "אמר", "חוץ", "מן", "המתנות", "פטור", "מן", "המתנות"]

abbrev owes2462 (ownerPriestOrGentile excluded : Bool) : Bool := !ownerPriestOrGentile && !excluded

theorem textualCase  :
    ((words.drop 0).take 7 = ["השוחט", "לכהן", "ולעובד", "כוכבים", "פטור", "מן", "המתנות"]) ∧
    (owes2462 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["ואם", "אמר", "חוץ", "מן", "המתנות", "פטור", "מן", "המתנות"]) ∧
    (owes2462 false true = false ∧ owes2462 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughteringForAPriest

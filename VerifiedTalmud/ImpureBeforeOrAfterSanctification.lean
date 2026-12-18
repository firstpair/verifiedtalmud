import VerifiedTalmud.Catalog
/-! 22b:8. The flag says whether sanctified in a vessel. Burned. -/
namespace Talmud.ImpureBeforeOrAfterSanctification
open Catalog

def words : List String := ["נטמאת", "מנחתה", "עד", "שלא", "קדשה", "בכלי", "הרי", "היא", "ככל", "המנחות", "ותפדה", "ואם", "משקדשה", "בכלי", "הרי", "היא", "ככל", "המנחות", "ותשרף", "ואלו", "שמנחותיהן", "נשרפות"]

abbrev burned3458 (sanctified : Bool) : Bool := sanctified

theorem textualCase  :
    ((words.drop 0).take 11 = ["נטמאת", "מנחתה", "עד", "שלא", "קדשה", "בכלי", "הרי", "היא", "ככל", "המנחות", "ותפדה"]) ∧
    (burned3458 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["ואם", "משקדשה", "בכלי", "הרי", "היא", "ככל", "המנחות", "ותשרף"]) ∧
    (burned3458 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureBeforeOrAfterSanctification

import VerifiedTalmud.Catalog
/-! 4a:6. The flag says whether it is the sinner’s or jealousy offering. The Gemara asks. -/
namespace Talmud.JealousyOfferingNotForItsSake
open Catalog

def words : List String := ["חוץ", "ממנחת", "חוטא", "ומנחת", "קנאות:", "בשלמא", "מנחת", "חוטא", "חטאת", "קרייה", "רחמנא", "(ויקרא", "ה,", "יא)", "לא", "ישים", "עליה", "שמן", "ולא", "יתן", "עליה", "לבונה", "כי", "חטאת", "היא", "וגו'", "אלא", "מנחת", "קנאות", "מנלן"]

abbrev fit3164 (sinnerOrJealousy : Bool) : Bool := !sinnerOrJealousy

theorem textualCase  :
    ((words.drop 0).take 5 = ["חוץ", "ממנחת", "חוטא", "ומנחת", "קנאות:"]) ∧
    (fit3164 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["אלא", "מנחת", "קנאות", "מנלן"]) ∧
    (fit3164 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JealousyOfferingNotForItsSake

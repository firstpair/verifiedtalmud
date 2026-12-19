import VerifiedTalmud.Catalog
/-! 29b:3–4. A prohibition. A positive command. -/
namespace Talmud.NotPermittedToRedeem
open Catalog

def paragraph3 : List String := ["גמ׳", "המוכר", "שדהו", "בשעת", "היובל", "וכו'", "אינו", "גואל", "לא", "קתני", "אלא", "אינו", "מותר", "לגאול", "אלמא", "קסבר", "איסורא", "נמי", "איכא", "דאפילו", "קרקושי", "זוזי", "נמי", "אסור"]
def paragraph4 : List String := ["ולא", "מיבעיא", "מוכר", "דקאי", "בעשה", "דכתיב", "(ויקרא", "כה,", "טו)", "במספר", "שני", "תבואות", "ימכר", "לך", "אלא", "אפילו", "לוקח", "נמי", "קאי", "בעשה", "דבעינן", "{ויקרא", "כה", "}", "שנים", "תקנה", "וליכא"]

def words : List String := paragraph3 ++ paragraph4
abbrev permitted4034 : Bool := false

theorem textualCase  :
    ((words.drop 6).take 8 = ["אינו", "גואל", "לא", "קתני", "אלא", "אינו", "מותר", "לגאול"]) ∧
    (permitted4034 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 6 = ["אלא", "אפילו", "לוקח", "נמי", "קאי", "בעשה"]) ∧
    (permitted4034 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotPermittedToRedeem

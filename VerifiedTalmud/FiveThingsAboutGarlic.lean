import VerifiedTalmud.Catalog
/-! 82a:11–12. Five things: it satisfies, warms, brightens the face, increases seed and kills intestinal lice; some add that it brings love and removes jealousy, not counted here. So that bread is available when the poor come begging; the flags mark early baking and the arrival of the poor. -/
namespace Talmud.FiveThingsAboutGarlic
open Catalog

def paragraph11 : List String := ["ת\"ר", "חמשה", "דברים", "נאמרו", "בשום", "משביע", "ומשחין", "ומצהיל", "פנים", "ומרבה", "הזרע", "והורג", "כנים", "שבבני", "מעיים", "וי\"א", "מכניס", "אהבה", "ומוציא", "את", "הקנאה:"]
def paragraph12 : List String := ["ושתהא", "אשה", "משכמת", "ואופה", "כדי", "שתהא", "פת", "מצויה", "לעניים:"]

def words : List String := paragraph11 ++ paragraph12
abbrev garlicBenefits : List String := ["satisfies", "warms", "brightens the face", "increases seed", "kills intestinal lice"]
abbrev breadForPoor (bakesEarly poorArrive : Bool) : Bool := bakesEarly && poorArrive

theorem textualCase  :
    ((words.drop 1).take 4 = ["חמשה", "דברים", "נאמרו", "בשום"]) ∧
    (garlicBenefits.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 22).take 7 = ["אשה", "משכמת", "ואופה", "כדי", "שתהא", "פת", "מצויה"]) ∧
    (breadForPoor true p = p ∧ breadForPoor false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FiveThingsAboutGarlic

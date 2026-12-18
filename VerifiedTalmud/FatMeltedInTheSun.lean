import VerifiedTalmud.Catalog
/-! 50a:9–11. The flag says whether it was melted in fire rather than the sun. It putrefied first and became like dust. -/
namespace Talmud.FatMeltedInTheSun
open Catalog

def paragraph9 : List String := ["אלא", "למ\"ד", "טומאה", "חמורה", "עד", "לכלב", "מאי", "איכא", "למימר"]
def paragraph10 : List String := ["תא", "שמע", "המחוהו", "באור", "טמא", "בחמה", "טהור", "ואי", "ס\"ד", "עד", "לכלב", "אפי'", "בחמה", "נמי"]
def paragraph11 : List String := ["אימת", "ממחי", "ליה", "בתר", "דאסרוח", "בחמה", "כיון", "דאסרח", "הוה", "ליה", "עפר"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev impure2280 (fire : Bool) := fire

theorem textualCase  :
    ((words.drop 11).take 3 = ["המחוהו", "באור", "טמא"]) ∧
    (impure2280 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 2 = ["בחמה", "טהור"]) ∧
    (impure2280 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatMeltedInTheSun

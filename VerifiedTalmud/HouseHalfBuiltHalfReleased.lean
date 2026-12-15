import VerifiedTalmud.Catalog
/-! 44a:9. The first flag marks a levirate marriage with one widow, the second a ḥalitza with another. Only when both happen would people say the house was partly built and partly released. The first flag says ḥalitza came first, the second that levirate marriage with the other widow followed. Levirate marriage after ḥalitza transgresses “shall not build”; levirate marriage first, then ḥalitza, does not. -/
namespace Talmud.HouseHalfBuiltHalfReleased
open Catalog

def words : List String := ["ועוד", "שלא", "יאמרו", "בית", "מקצתו", "בנוי", "ומקצתו", "חלוץ", "ויאמרו", "אי", "דמייבם", "והדר", "חליץ", "הכי", "נמי", "אלא", "[דלמא]", "חליץ", "והדר", "מייבם", "וקם", "ליה", "בלא", "יבנה"]

abbrev mixedHouse (built released : Bool) : Bool := built && released
abbrev violatesShallNotBuild (halitzaFirst yibumAfter : Bool) : Bool := halitzaFirst && yibumAfter

theorem textualCase (b r : Bool) :
    ((words.drop 1).take 7 = ["שלא", "יאמרו", "בית", "מקצתו", "בנוי", "ומקצתו", "חלוץ"]) ∧
    (mixedHouse b r = true ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence (h y : Bool) :
    ((words.drop 17).take 7 = ["חליץ", "והדר", "מייבם", "וקם", "ליה", "בלא", "יבנה"]) ∧
    (violatesShallNotBuild h y = true ↔ h = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

end Talmud.HouseHalfBuiltHalfReleased

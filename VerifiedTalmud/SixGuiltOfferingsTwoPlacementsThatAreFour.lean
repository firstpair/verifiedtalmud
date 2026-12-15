import VerifiedTalmud.Catalog
/-! 54b:10–11. The mishna names the guilt offerings for robbery, misuse of consecrated property, a designated maidservant, a nazirite, a leper and an uncertain transgression: six. Their blood requires two placements that are four: each placement on a corner is seen on two sides of the altar, so n placements give 2n sprinklings. -/
namespace Talmud.SixGuiltOfferingsTwoPlacementsThatAreFour
open Catalog

def paragraph10 : List String := ["מתני׳", "זבחי", "שלמי", "צבור", "ואשמות", "אלו", "הן", "אשמות", "אשם", "גזילות", "אשם", "מעילות", "אשם", "שפחה", "חרופה", "אשם", "נזיר", "אשם", "מצורע", "אשם", "תלוי"]
def paragraph11 : List String := ["שחיטתן", "בצפון", "וקיבול", "דמן", "בכלי", "שרת", "בצפון", "ודמן", "טעון", "שתי", "מתנות", "שהן", "ארבע", "ונאכלין", "לפנים", "מן", "הקלעים", "לזכרי", "כהונה", "לכל", "מאכל", "ליום", "ולילה", "עד", "חצות:"]

def words : List String := paragraph10 ++ paragraph11
abbrev guiltOfferings : List String := ["robbery", "misuse of consecrated property", "designated maidservant", "nazirite", "leper", "uncertain"]
abbrev sprinklings (placements : Nat) : Nat := 2 * placements

theorem textualCase  :
    ((words.drop 8).take 13 = ["אשם", "גזילות", "אשם", "מעילות", "אשם", "שפחה", "חרופה", "אשם", "נזיר", "אשם", "מצורע", "אשם", "תלוי"]) ∧
    (guiltOfferings.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 28).take 6 = ["ודמן", "טעון", "שתי", "מתנות", "שהן", "ארבע"]) ∧
    (sprinklings n = 2 * n ∧ sprinklings 2 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold sprinklings
  omega

end Talmud.SixGuiltOfferingsTwoPlacementsThatAreFour

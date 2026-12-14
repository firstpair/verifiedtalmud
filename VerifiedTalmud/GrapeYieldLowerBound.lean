import VerifiedTalmud.Catalog
/-! 111b:15. Read thirty jars as a lower bound per grape within the narrative. Assume additive yields. Use the same lower bound for each grape. This is an inference within the imagery. -/
namespace Talmud.GrapeYieldLowerBound
open Catalog

def words : List String := ["(דברים", "לב,", "יד)", "ודם", "ענב", "תשתה", "חמר", "אמרו", "לא", "כעולם", "הזה", "העולם", "הבא", "העולם", "הזה", "יש", "בו", "צער", "לבצור", "ולדרוך", "העולם", "הבא", "מביא", "ענוה", "אחת", "בקרון", "או", "בספינה", "ומניחה", "בזוית", "ביתו", "ומספק", "הימנה", "כפטוס", "גדול", "ועציו", "מסיקין", "תחת", "התבשיל", "ואין", "לך", "כל", "ענבה", "וענבה", "שאין", "בה", "שלשים", "גרבי", "יין", "שנא'", "(דברים", "לב,", "יד)", "ודם", "ענב", "תשתה", "חמר", "אל", "תקרי", "חמר", "אלא", "חומר"]

theorem textualCase (a b : Nat) :
    ((words.drop 46).take 3 = ["שלשים", "גרבי", "יין"]) ∧
    (30 ≤ a → 30 ≤ b → 60 ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    ((words.drop 39).take 10 = ["ואין", "לך", "כל", "ענבה", "וענבה", "שאין", "בה", "שלשים", "גרבי", "יין"]) ∧
    (30 ≤ a → 30 ≤ b → a+b = 60 → a = 30 ∧ b = 30) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GrapeYieldLowerBound

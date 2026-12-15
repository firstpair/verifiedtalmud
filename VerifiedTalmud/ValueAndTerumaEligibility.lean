import VerifiedTalmud.Catalog
/-! 43a:5–7. Fix all other qualifications for teruma in the historical case. Born denotes birth in the household as opposed to purchase. Separate the rule derived from the verse from the ensuing question whether a zero valuation can occur. -/
namespace Talmud.ValueAndTerumaEligibility
open Catalog

def paragraph5 : List String := ["ועדיין", "אני", "אומר", "יליד", "בית", "בין", "שיש", "בו", "שוה", "כסף", "בין", "שאין", "בו", "שוה", "כסף", "אוכל", "קנין", "כסף", "יש", "בו", "שוה", "כסף", "אוכל", "אין", "בו", "שוה", "כסף", "אינו", "אוכל", "ת\"ל", "(ויקרא", "כב,", "יא)", "קנין", "כספו", "ויליד", "ביתו", "מה", "יליד", "בית", "אע\"פ", "שאינו", "שוה", "כלום", "אוכל", "אף", "קנין", "כספו", "אע\"פ", "שאינו", "שוה", "כלום", "אוכל"]
def paragraph6 : List String := ["ואי", "סלקא", "דעתך", "עבד", "שמכרו", "רבו", "לקנס", "מכור", "מי", "איכא", "עבדא", "דלא", "מזדבין", "לקנסא", "אין", "איכא", "עבד", "טרפה"]
def paragraph7 : List String := ["והא", "חזי", "למיקם", "קמיה", "במנוול", "ומוכה", "שחין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev proposed (born valuable : Bool) := born || valuable
abbrev compared (_born _valuable : Bool) := true

theorem textualCase (b v : Bool) :
    ((words.drop 16).take 13 = ["קנין", "כסף", "יש", "בו", "שוה", "כסף", "אוכל", "אין", "בו", "שוה", "כסף", "אינו", "אוכל"] ∧
     (words.drop 45).take 8 = ["אף", "קנין", "כספו", "אע\"פ", "שאינו", "שוה", "כלום", "אוכל"]) ∧
    (proposed b v ≠ compared b v ↔ b = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

theorem consequence (b : Bool) :
    ((words.drop 37).take 8 = ["מה", "יליד", "בית", "אע\"פ", "שאינו", "שוה", "כלום", "אוכל"] ∧
     (words.drop 45).take 8 = ["אף", "קנין", "כספו", "אע\"פ", "שאינו", "שוה", "כלום", "אוכל"]) ∧
    ((proposed b true ≠ proposed b false ∧ compared b true = compared b false) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ValueAndTerumaEligibility

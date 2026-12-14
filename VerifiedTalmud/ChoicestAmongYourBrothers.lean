import VerifiedTalmud.Catalog
/-! 88a:5–6. The flags mark that the man is a brother and that he is of the choicest of the brothers. A king must be from the choicest, which excludes both. The flags mark that the man is a brother and that he is otherwise disqualified. Witnesses are called brothers, so a brother with no other disqualification would testify. -/
namespace Talmud.ChoicestAmongYourBrothers
open Catalog

def paragraph5 : List String := ["אלא", "מעתה", "לרבנן", "עבד", "יהא", "כשר", "למלכות", "אמרי", "ולטעמיך", "תיקשי", "לך", "גר", "לדברי", "הכל", "אלא", "אמר", "קרא", "(דברים", "יז,", "טו)", "מקרב", "אחיך", "ממובחר", "שבאחיך"]
def paragraph6 : List String := ["אלא", "מעתה", "לרבנן", "יהא", "עבד", "כשר", "לעדות", "דכתיב", "(דברים", "יט,", "יח)", "והנה", "עד", "שקר", "העד", "שקר", "ענה", "באחיו"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitForKing (brother choicest : Bool) : Bool := brother && choicest
abbrev fitWitness (brother disqualified : Bool) : Bool := brother && !disqualified

theorem textualCase (c : Bool) :
    ((words.drop 20).take 4 = ["מקרב", "אחיך", "ממובחר", "שבאחיך"]) ∧
    (fitForKing true false = false ∧ fitForKing true true = true ∧ fitForKing false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    ((words.drop 38).take 4 = ["העד", "שקר", "ענה", "באחיו"]) ∧
    (fitWitness true false = true ∧ fitWitness b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ChoicestAmongYourBrothers

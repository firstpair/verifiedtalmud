import VerifiedTalmud.Catalog
/-! 3a:1–2. The objection requires a person of sufficient impurity rank and a susceptible intermediary. The creeping animal answer removes the first condition. The alternative retains the primary source and changes susceptibility of the intermediary. Each answer now removes a different necessary condition. -/
namespace Talmud.TwoWaysToBreakTheImpurityChain
open Catalog

def paragraph1 : List String := ["חרב", "הרי", "הוא", "כחלל", "אב", "הטומאה", "הוא", "לטמייה", "לסכין", "ואזל", "סכין", "וטמיתיה", "לבשר"]
def paragraph2 : List String := ["אלא", "דאיטמי", "בשרץ", "ואי", "בעית", "אימא", "לעולם", "דאיטמי", "במת", "וכגון", "שבדק", "קרומית", "של", "קנה", "ושחט", "בה", "דתניא", "בכל", "שוחטים", "בין", "בצור", "בין", "בזכוכית", "בין", "בקרומית", "של", "קנה"]

def words : List String := paragraph1 ++ paragraph2
abbrev transmits114 (primary susceptible : Bool) := primary && susceptible

theorem textualCase (s : Bool) :
    ((words.drop 4).take 3 = ["אב", "הטומאה", "הוא"] ∧
     (words.drop 13).take 3 = ["אלא", "דאיטמי", "בשרץ"]) ∧
    (transmits114 false s = false ∧ (transmits114 true s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 16).take 6 = ["ואי", "בעית", "אימא", "לעולם", "דאיטמי", "במת"] ∧
     (words.drop 24).take 3 = ["קרומית", "של", "קנה"]) ∧
    (transmits114 p false = transmits114 false p ∧ transmits114 true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoWaysToBreakTheImpurityChain

import VerifiedTalmud.Catalog
/-! 27a:3. Both readings require testimony in the Ashkelon collateral case. Generalization is the disputed step. The reply limits this requirement to collateral and distinguishes ordinary imprisonment for a debt. -/
namespace Talmud.TheLimitsOfTheAshkelonEvidence
open Catalog

def words : List String := ["והא", "אשקלון", "דעל", "ידי", "ממון", "הוה", "וטעמא", "דעדים", "מעידין", "אותה", "הא", "אין", "עדים", "מעידין", "אותה", "לא", "מאי", "לאו", "לא", "שנא", "הורהנה", "ולא", "שנא", "נחבשה", "לא", "הורהנה", "שאני"]

abbrev needs425 (general collateral : Bool) := general || collateral

theorem textualCase (g : Bool) :
    ((words.drop 0).take 6 = ["והא", "אשקלון", "דעל", "ידי", "ממון", "הוה"] ∧
     (words.drop 6).take 4 = ["וטעמא", "דעדים", "מעידין", "אותה"]) ∧
    (needs425 g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    ((words.drop 16).take 8 = ["מאי", "לאו", "לא", "שנא", "הורהנה", "ולא", "שנא", "נחבשה"] ∧
     (words.drop 24).take 3 = ["לא", "הורהנה", "שאני"]) ∧
    (needs425 true c ≠ needs425 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheLimitsOfTheAshkelonEvidence

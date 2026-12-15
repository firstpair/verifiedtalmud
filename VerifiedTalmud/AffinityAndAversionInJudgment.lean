import VerifiedTalmud.Catalog
/-! 29a:9–11. Use the view that extends disqualification to witnesses and exchange the two sources of bias. Test only this ground of disqualification. The Rabbis apply it to judges while the broader reading includes witnesses. -/
namespace Talmud.AffinityAndAversionInJudgment
open Catalog

def paragraph9 : List String := ["מידי", "אוהב", "כתיב", "אלא", "סברא", "הוא", "אויב", "מאי", "טעמא", "משום", "דמרחקא", "דעתיה", "אוהב", "נמי", "מקרבא", "דעתיה"]
def paragraph10 : List String := ["ורבנן", "האי", "לא", "אויב", "לו", "ולא", "מבקש", "רעתו", "מאי", "דרשי", "ביה"]
def paragraph11 : List String := ["חד", "לדיין"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev excluded (extendToWitness judge loves hates : Bool) := (judge || extendToWitness) && (loves || hates)

theorem textualCase (l h : Bool) :
    ((words.drop 6).take 10 = ["אויב", "מאי", "טעמא", "משום", "דמרחקא", "דעתיה", "אוהב", "נמי", "מקרבא", "דעתיה"]) ∧
    (excluded true false l h = excluded true false h l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem consequence (j l h : Bool) :
    ((words.drop 16).take 11 = ["ורבנן", "האי", "לא", "אויב", "לו", "ולא", "מבקש", "רעתו", "מאי", "דרשי", "ביה"] ∧
     (words.drop 27).take 2 = ["חד", "לדיין"]) ∧
    (excluded true j l h ≠ excluded false j l h ↔ j = false ∧ (l = true ∨ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases l <;> cases h <;> decide

end Talmud.AffinityAndAversionInJudgment

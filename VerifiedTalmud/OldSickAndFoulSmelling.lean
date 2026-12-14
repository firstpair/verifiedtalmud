import VerifiedTalmud.Catalog
/-! 41a:12–13. An exclusion reaches a further case only if it is written for it or its reason holds there. The old animal is excluded because it will not recover, and the sick one may recover; conversely sickness is unusual and old age is not. The old and the sick are weak and not repulsive; the foul-smelling animal is repulsive and not weak. Neither reason carries over, so three exclusions are needed. -/
namespace Talmud.OldSickAndFoulSmelling
open Catalog

def paragraph12 : List String := ["וצריכי", "דאי", "כתב", "רחמנא", "למעוטי", "זקן", "דלא", "הדר", "בריא", "אבל", "חולה", "דהדר", "בריא", "אימא", "לא", "ואי", "כתב", "למעוטי", "חולה", "דלאו", "אורחיה", "אבל", "זקן", "דהיינו", "אורחיה", "אימא", "לא"]
def paragraph13 : List String := ["ואי", "כתב", "רחמנא", "תרי", "למעוטי", "הני", "דכחישי", "אבל", "מזוהם", "דלא", "כחיש", "אימא", "לא", "ואי", "נמי", "למעוטי", "מזוהם", "משום", "דמאיס", "אבל", "הני", "דלא", "מאיסי", "אימא", "לא", "צריכי:"]

def words : List String := paragraph12 ++ paragraph13
abbrev extendsTo (reasonHoldsThere written : Bool) := written || reasonHoldsThere
abbrev coveredBy (sourceWeak sourceRepulsive targetWeak targetRepulsive : Bool) := (sourceWeak && targetWeak) || (sourceRepulsive && targetRepulsive)

theorem textualCase (w : Bool) :
    ((words.drop 4).take 11 = ["למעוטי", "זקן", "דלא", "הדר", "בריא", "אבל", "חולה", "דהדר", "בריא", "אימא", "לא"]) ∧
    (extendsTo false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r w : Bool) :
    ((words.drop 31).take 9 = ["למעוטי", "הני", "דכחישי", "אבל", "מזוהם", "דלא", "כחיש", "אימא", "לא"]) ∧
    (coveredBy true false false r = false ∧ coveredBy false true w false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.OldSickAndFoulSmelling

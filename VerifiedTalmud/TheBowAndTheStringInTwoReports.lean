import VerifiedTalmud.Catalog
/-! 50a:2–3. True denotes the curved side and false the straight side. Preserve dispute as a distinct status. The straight side is now permitted by agreement, so precisely the other side remains disputed. -/
namespace Talmud.TheBowAndTheStringInTwoReports
open Catalog

def paragraph2 : List String := ["דאקשתא", "כולי", "עלמא", "לא", "פליגי", "דאסיר", "כי", "פליגי", "דאייתרא"]
def paragraph3 : List String := ["איכא", "דאמרי", "דאייתרא", "כולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "דאקשתא"]

def words : List String := paragraph2 ++ paragraph3
inductive Status56 where | forbidden | permitted | disputed deriving DecidableEq
open Status56
abbrev report56 (alternate bow : Bool) := if alternate then (if bow then disputed else permitted) else (if bow then forbidden else disputed)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 9 = ["דאקשתא", "כולי", "עלמא", "לא", "פליגי", "דאסיר", "כי", "פליגי", "דאייתרא"]) ∧
    ((report56 false b = disputed ↔ b = false) ∧ (report56 false b = forbidden ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 11).take 9 = ["דאייתרא", "כולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "דאקשתא"]) ∧
    ((report56 true b = disputed ↔ report56 false b ≠ disputed) ∧ (report56 true b = permitted ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheBowAndTheStringInTwoReports

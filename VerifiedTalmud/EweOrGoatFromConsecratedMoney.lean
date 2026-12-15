import VerifiedTalmud.Catalog
/-! 27b:12–13. The flags mark money for a ewe and money for a goat. From either the other may be brought. Levels: 2 ewe or goat, 1 bird, 0 tenth of an ephah. Poorer, he goes down one level; richer, up one. -/
namespace Talmud.EweOrGoatFromConsecratedMoney
open Catalog

def paragraph12 : List String := ["מתני׳", "מביאין", "מהקדש", "כשבה", "שעירה", "מהקדש", "שעירה", "כשבה", "ומהקדש", "כשבה", "ושעירה", "תורין", "ובני", "יונה", "ומהקדש", "תורין", "ובני", "יונה", "עשירית", "האיפה"]
def paragraph13 : List String := ["כיצד", "הפריש", "לכשבה", "או", "לשעירה", "העני", "יביא", "עוף", "העני", "יביא", "עשירית", "האיפה", "הפריש", "לעשירית", "האיפה", "העשיר", "יביא", "עוף", "העשיר", "יביא", "כשבה", "ושעירה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev interchangeable (ewe goat : Bool) : Bool := ewe || goat
abbrev level (designated : Nat) (poorer richer : Bool) : Nat := if poorer then designated - 1 else if richer then designated + 1 else designated

theorem textualCase (e g : Bool) :
    ((words.drop 1).take 4 = ["מביאין", "מהקדש", "כשבה", "שעירה"]) ∧
    (interchangeable e g = true ↔ e = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases g <;> decide

theorem consequence  :
    ((words.drop 21).take 7 = ["הפריש", "לכשבה", "או", "לשעירה", "העני", "יביא", "עוף"]) ∧
    (level 2 true false = 1 ∧ level 0 false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EweOrGoatFromConsecratedMoney

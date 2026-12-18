import VerifiedTalmud.Catalog
/-! 27b:14–15. Levels: 0 lamb or goat, 1 birds, 2 a tenth of an ephah. Money may move within a level or to a poorer one. From animals to birds and from birds to flour are both downward. -/
namespace Talmud.SlidingScaleFromConsecratedMoney
open Catalog

def paragraph14 : List String := ["גמ׳", "מנה\"מ", "דת\"ר", "(ויקרא", "ה,", "ו)", "מחטאתו", "מחטאתו", "על", "חטאתו", "מה", "תלמוד", "לומר"]
def paragraph15 : List String := ["מנין", "אתה", "אומר", "שמביאין", "מהקדש", "כשבה", "שעירה", "ומהקדש", "שעירה", "כשבה", "ומהקדש", "כשבה", "ושעירה", "תורים", "ובני", "יונה", "ומהקדש", "תורין", "ובני", "יונה", "עשירית", "האיפה"]

def words : List String := paragraph14 ++ paragraph15
abbrev transfer2361 (a b : Nat) : Bool := a ≤ b

theorem textualCase  :
    ((words.drop 13).take 10 = ["מנין", "אתה", "אומר", "שמביאין", "מהקדש", "כשבה", "שעירה", "ומהקדש", "שעירה", "כשבה"]) ∧
    (transfer2361 0 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 6 = ["ומהקדש", "תורין", "ובני", "יונה", "עשירית", "האיפה"]) ∧
    (transfer2361 1 2 = true ∧ transfer2361 0 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlidingScaleFromConsecratedMoney

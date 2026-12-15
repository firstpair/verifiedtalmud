import VerifiedTalmud.Catalog
/-! 67b:15. The first flag marks a ritual formula, the second that it is this toast to the Sages. The toast is not an Amorite practice. On every cup he brought he said it: the number of toasts equals the number of cups. -/
namespace Talmud.WineAndLifeToTheSages
open Catalog

def words : List String := ["חמרא", "וחיי", "לפום", "רבנן", "אין", "בו", "משום", "דרכי", "האמורי", "מעשה", "ברבי", "עקיבא", "שעשה", "משתה", "לבנו", "ועל", "כל", "כוס", "וכוס", "שהביא", "אמר", "חמרא", "וחיי", "לפום", "רבנן", "חיי", "וחמרא", "לפום", "רבנן", "ולפום", "תלמידיהון:"]

abbrev amorite (ritual toastToSages : Bool) : Bool := ritual && !toastToSages
abbrev everyCup (cups toasts : Nat) : Bool := cups == toasts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 2 = ["ברבי", "עקיבא"]) else
  false

theorem textualCase (r t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 9 = ["חמרא", "וחיי", "לפום", "רבנן", "אין", "בו", "משום", "דרכי", "האמורי"]) ∧
    (amorite r t = true ↔ r = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["מעשה", "ברבי", "עקיבא", "שעשה", "משתה", "לבנו"]) ∧
    (everyCup 3 3 = true ∧ everyCup 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineAndLifeToTheSages

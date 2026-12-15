import VerifiedTalmud.Catalog
/-! 73b:2–3. The flags mark that a courtyard resident forgot, that an alley resident forgot, and that the carrying is in the alley. A courtyard resident’s omission leaves carrying permitted everywhere. Same flags. Then carrying is permitted in the courtyards and forbidden in the alley, since the alley is to the courtyards as a courtyard to houses. -/
namespace Talmud.AlleyMergerForgottenResident
open Catalog

def paragraph2 : List String := ["עירבו", "בחצירות", "ונשתתפו", "במבוי", "ושכח", "אחד", "מבני", "חצר", "ולא", "עירב", "מותרין", "כאן", "וכאן"]
def paragraph3 : List String := ["מבני", "מבוי", "ולא", "נשתתף", "מותרין", "בחצירות", "ואסורין", "במבוי", "שהמבוי", "לחצירות", "כחצר", "לבתים:"]

def words : List String := paragraph2 ++ paragraph3
abbrev carryOK (courtyardForgot alleyForgot inAlley : Bool) : Bool := !(alleyForgot && inAlley)

theorem textualCase (w : Bool) :
    ((words.drop 4).take 9 = ["ושכח", "אחד", "מבני", "חצר", "ולא", "עירב", "מותרין", "כאן", "וכאן"]) ∧
    (carryOK true false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    ((words.drop 17).take 4 = ["מותרין", "בחצירות", "ואסורין", "במבוי"]) ∧
    (carryOK c true true = false ∧ carryOK c true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AlleyMergerForgottenResident

import VerifiedTalmud.Catalog
/-! 50b:2–3. An impure bed half of which was stolen, lost or divided is pure; when restored it becomes susceptible again from then on. The first flag is that it was divided; the second a new contact with impurity after it was restored. Restoration does not bring back the old impurity retroactively; likewise once diners were counted in a zimmun in their place, the zimmun has left them. -/
namespace Talmud.HalfStolenBedRegainsImpurity
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתנן", "מטה", "שנגנבה", "חציה", "או", "שאבדה", "חציה", "או", "שחלקוה", "אחין", "או", "שותפין", "טהורה", "החזירוה", "מקבלת", "טומאה", "מכאן", "ולהבא"]
def paragraph3 : List String := ["מכאן", "ולהבא", "אין", "למפרע", "לא", "אלמא", "כיון", "דפלגוה", "פרח", "לה", "טומאה", "מינה", "ה\"נ", "כיון", "דאזמון", "עלייהו", "פרח", "זימון", "מינייהו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev impureNow (divided newContact : Bool) := !divided || newContact

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 12 = ["מטה", "שנגנבה", "חציה", "או", "שאבדה", "חציה", "או", "שחלקוה", "אחין", "או", "שותפין", "טהורה"]) ∧
    (impureNow true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 5 = ["מכאן", "ולהבא", "אין", "למפרע", "לא"]) ∧
    (impureNow true false = false ∧ impureNow d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HalfStolenBedRegainsImpurity

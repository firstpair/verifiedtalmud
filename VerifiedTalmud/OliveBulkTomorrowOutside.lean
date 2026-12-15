import VerifiedTalmud.Catalog
/-! 31a:1–2. The first flag marks the weaker case, the second the stronger. If even “an olive-bulk and an olive-bulk” counts as one general term, then “an olive-bulk the next day outside” follows all the more. In the other version the order is reversed: if “an olive-bulk the next day outside” counts as separate terms, “an olive-bulk, an olive-bulk” follows all the more. Either way the stronger case follows once the weaker holds. -/
namespace Talmud.OliveBulkTomorrowOutside
open Catalog

def paragraph1 : List String := ["השתא", "כזית", "וכזית", "כללא", "כזית", "למחר", "בחוץ", "מיבעיא"]
def paragraph2 : List String := ["(לישנא", "אחרינא", "כזית", "למחר", "בחוץ", "פרטא", "כזית", "כזית", "מיבעיא)"]

def words : List String := paragraph1 ++ paragraph2
abbrev aFortiori (weakerCaseHolds strongerCaseHolds : Bool) : Bool := !weakerCaseHolds || strongerCaseHolds

theorem textualCase (s : Bool) :
    ((words.drop 1).take 3 = ["כזית", "וכזית", "כללא"]) ∧
    (aFortiori true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 13).take 1 = ["פרטא"]) ∧
    (aFortiori w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OliveBulkTomorrowOutside

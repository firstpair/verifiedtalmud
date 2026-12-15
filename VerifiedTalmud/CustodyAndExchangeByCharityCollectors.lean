import VerifiedTalmud.Catalog
/-! 8b:16–17. Treat found money and a private repayment alike in the prescribed temporary custody arrangement. Compare outside transactions with self-dealing under the two cited rules when supplies remain undistributed. -/
namespace Talmud.CustodyAndExchangeByCharityCollectors
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "גבאי", "צדקה", "אינן", "רשאין", "לפרוש", "זה", "מזה", "אבל", "פורש", "זה", "לשער", "וזה", "לחנות", "מצא", "מעות", "בשוק", "לא", "יתנם", "בתוך", "כיסו", "אלא", "נותנן", "לתוך", "ארנקי", "של", "צדקה", "ולכשיבא", "לביתו", "יטלם", "כיוצא", "בו", "היה", "נושה", "בחבירו", "מנה", "ופרעו", "בשוק", "לא", "יתננו", "לתוך", "כיסו", "אלא", "נותנן", "לתוך", "ארנקי", "של", "צדקה", "ולכשיבא", "לביתו", "יטלם"]
def paragraph17 : List String := ["תנו", "רבנן", "גבאי", "צדקה", "שאין", "להם", "עניים", "לחלק", "פורטין", "לאחרים", "ואין", "פורטין", "לעצמן", "גבאי", "תמחוי", "שאין", "להם", "עניים", "לחלק", "מוכרין", "לאחרים", "ואין", "מוכרין", "לעצמן", "מעות", "של", "צדקה", "אין", "מונין", "אותן", "שתים", "אלא", "אחת", "אחת"]

def words : List String := paragraph16 ++ paragraph17
abbrev custody (home personal : Bool) := home && personal
abbrev outsideTransaction (unallocated selfDeal : Bool) := unallocated && !selfDeal

theorem textualCase (p : Bool) :
    ((words.drop 15).take 7 = ["מצא", "מעות", "בשוק", "לא", "יתנם", "בתוך", "כיסו"] ∧
     (words.drop 28).take 3 = ["ולכשיבא", "לביתו", "יטלם"] ∧
     (words.drop 33).take 6 = ["היה", "נושה", "בחבירו", "מנה", "ופרעו", "בשוק"]) ∧
    (custody false p = false ∧ custody true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 60).take 5 = ["פורטין", "לאחרים", "ואין", "פורטין", "לעצמן"] ∧
     (words.drop 71).take 5 = ["מוכרין", "לאחרים", "ואין", "מוכרין", "לעצמן"]) ∧
    (outsideTransaction true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CustodyAndExchangeByCharityCollectors

import VerifiedTalmud.Catalog
/-! 90a:18. The question cites the offerings themselves. The proposal after אימא specifies their money. Track only which object carries the reservation. Restricting it to money removes this objection to full consecration of the animal. -/
namespace Talmud.ConsecratingTheMoneyOrTheLamb
open Catalog

def words : List String := ["הא", "קתני", "בהדיא", "שעל", "מנת", "כן", "הקדישו", "ישראל", "את", "פסחיהן", "אימא", "שעל", "מנת", "כן", "הקדישו", "ישראל", "מעות", "פסחיהן:"]

abbrev object206 := (words.drop 8).take 2
abbrev revised206 := words.drop 16
abbrev reservation206 (moneyReading moneyObject : Bool) := moneyReading == moneyObject

theorem textualCase  :
    ((words.drop 8).take 2 = ["את", "פסחיהן"] ∧
     (words.drop 16).take 2 = ["מעות", "פסחיהן:"]) ∧
    (object206 = ["את","פסחיהן"] ∧ revised206 = ["מעות","פסחיהן:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 3).take 7 = ["שעל", "מנת", "כן", "הקדישו", "ישראל", "את", "פסחיהן"] ∧
     (words.drop 10).take 8 = ["אימא", "שעל", "מנת", "כן", "הקדישו", "ישראל", "מעות", "פסחיהן:"]) ∧
    (reservation206 true m = m ∧ reservation206 false m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConsecratingTheMoneyOrTheLamb

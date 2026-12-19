import VerifiedTalmud.Catalog
/-! 78a:1. In the stated betrothal cases use the first coordinate for permission to transfer and the second for effectiveness once done. Apply the same pair to sale and gift. For property received since betrothal Hillel opposes the proposed sale. Both uphold a completed transfer. No later marriage is assumed. -/
namespace Talmud.SaleBeforeAndAfterBetrothal
open Catalog

def words : List String := ["מתני׳", "האשה", "שנפלו", "לה", "נכסים", "עד", "שלא", "תתארס", "מודים", "ב\"ש", "ובית", "הלל", "שמוכרת", "ונותנת", "וקיים", "נפלו", "לה", "משנתארסה", "ב\"ש", "אומרים", "תמכור", "ובית", "הלל", "אומרים", "לא", "תמכור", "אלו", "ואלו", "מודים", "שאם", "מכרה", "ונתנה", "קיים"]

def transfer (hillel acquiredAfter : Bool) := (!(hillel && acquiredAfter),true)

theorem textualCase (h : Bool) :
    ((words.drop 5).take 10 = ["עד", "שלא", "תתארס", "מודים", "ב\"ש", "ובית", "הלל", "שמוכרת", "ונותנת", "וקיים"]) ∧
    (transfer h false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 3 = ["נפלו", "לה", "משנתארסה"] ∧
     (words.drop 21).take 5 = ["ובית", "הלל", "אומרים", "לא", "תמכור"] ∧
     (words.drop 29).take 4 = ["שאם", "מכרה", "ונתנה", "קיים"]) ∧
    (((transfer false a).1 ≠ (transfer true a).1 ↔ a = true) ∧ (transfer true a).2 = (transfer false a).2 ∧ (transfer true a).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SaleBeforeAndAfterBetrothal

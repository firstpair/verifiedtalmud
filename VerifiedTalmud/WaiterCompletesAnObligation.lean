import VerifiedTalmud.Catalog
/-! 45b:1. Count eligible diners. The response on 45b explains why two welcome a third even if a voluntary zimmun were possible. Three diners already have the obligation before the waiter joins. -/
namespace Talmud.WaiterCompletesAnObligation
open Catalog

def words : List String := ["דניחא", "להו", "דמקבע", "להו", "בחובה", "(מעיקרא)"]

abbrev needed551 (diners : Nat) := diners < 3 ∧ 3 ≤ diners + 1

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["דניחא", "להו", "דמקבע", "להו", "בחובה"]) ∧
    (needed551 n ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold needed551
  omega

theorem consequence  :
    ((words.drop 2).take 4 = ["דמקבע", "להו", "בחובה", "(מעיקרא)"]) ∧
    (¬ needed551 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaiterCompletesAnObligation

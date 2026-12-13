import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 102b:13. The two opinions group the middle case with opposite neighbors in a three-case comparison.
MODEL: Use categories of prohibition as abstract classes. Count distinct classes in pairs only.
-/
namespace Talmud.ProhibitionPairing
open Catalog

def test (v : Person) (middle left : Bool) := if middle=false then 2 else if (v=«rabbi-yochanan-b-napacha» ∧ left=true) ∨ (v=«rabbi-shimon-b-lakish» ∧ left=false) then 2 else 1

theorem observability (m a : Bool) :
    test «rabbi-yochanan-b-napacha» m a=test «rabbi-shimon-b-lakish» m a ↔ m=false := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem conservation (s : Bool) :
    test «rabbi-yochanan-b-napacha» true s + test «rabbi-shimon-b-lakish» true s=3 ∧ test «rabbi-yochanan-b-napacha» true s=test «rabbi-shimon-b-lakish» true (!s) := by
  cases s <;> decide

end Talmud.ProhibitionPairing

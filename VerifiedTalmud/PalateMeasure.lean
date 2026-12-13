import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 103b:8-9. Rav Pappa locates the dispute in what remains on the palate. Both exclude what remains between the teeth.
MODEL: Compare swallowed and additionally tasted portions on a common olive scale.
-/
namespace Talmud.PalateMeasure
open Catalog

def test (v : Person) (unit swallowed palate _teeth : Nat) := unit≤swallowed+(if v=«rabbi-yochanan-b-napacha» then palate else 0)

theorem gap (u s p t : Nat) :
    (test «rabbi-yochanan-b-napacha» u s p t ∧ ¬test «rabbi-shimon-b-lakish» u s p t) ↔ s<u ∧ u-s≤p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem shift (u s p t n : Nat) :
    (test «rabbi-yochanan-b-napacha» u (s+n) (p-n) t ∧ test «rabbi-shimon-b-lakish» u (s+n) (p-n) t) ↔ u-s≤n := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.PalateMeasure

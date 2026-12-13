import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 13a:2-3. Rabban Yoḥanan ben Zakkai recounts a reply contrasting seventy or eighty years with five hundred to the firmament and five hundred through it.
MODEL: Use the narrative’s own walking-time units and the longer lifespan as an upper bound.
-/
namespace Talmud.FirmamentJourneyBound
open Catalog

def test (v : Person) (lives target : Nat) := v=«rabban-yochanan-b-zakkai» ∧ target≤80*lives

theorem criterion (n : Nat) :
    test «rabban-yochanan-b-zakkai» n 500 ↔ 7≤n := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test «rabban-yochanan-b-zakkai» n (500+500) ↔ 13≤n := by
  simp [test] at * <;> grind

end Talmud.FirmamentJourneyBound

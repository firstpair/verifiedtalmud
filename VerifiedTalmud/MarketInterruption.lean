import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:9:12. Rabbi Yoḥanan responds to a merchant who reports no sales since their meeting. Sometimes changing location matters.
MODEL: Use a cumulative sales count assumed nondecreasing. Explore what the reported pause entails without asserting that relocation causes sales.
-/
namespace Talmud.MarketInterruption
open Catalog

def test (v : Person) (atMeeting interim later : Nat) := v=«rabbi-yochanan-b-napacha» ∧ atMeeting≤interim ∧ interim≤later ∧ atMeeting=later

theorem criterion (a i l : Nat) (h : test «rabbi-yochanan-b-napacha» a i l) :
    a=i ∧ i=l := by
  simp [test] at * <;> grind

theorem boundary (a i l k : Nat) (h : test «rabbi-yochanan-b-napacha» a i l) :
    test «rabbi-yochanan-b-napacha» a (i+k) l ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.MarketInterruption

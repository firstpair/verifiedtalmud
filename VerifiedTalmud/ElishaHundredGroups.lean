import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 106a:4-5. Rav Yosef cites 2200 remaining scholars with Elisha and the discussion interprets a hundred per item.
MODEL: Assume disjoint groups of one hundred. Let b count the barley loaves and x other portions. Twenty loaves are supplied by the verse’s context in the English commentary, not enumerated in this Aramaic sentence.
-/
namespace Talmud.ElishaHundredGroups
open Catalog

def test (v w : Person) (b x : Nat) := v=«rav-yosef-b-chiyya» ∧ w=«elisha» ∧ (100*(b+x)=2200)

theorem criterion (b x : Nat) (q : test «rav-yosef-b-chiyya» «elisha» b x) :
    b+x=22 ∧ (x=2 ↔ b=20) := by
  simp [test,«rav-yosef-b-chiyya»,«elisha»] at * <;> grind

theorem boundary (b x k : Nat) (q : test «rav-yosef-b-chiyya» «elisha» b x) (h : k≤b) :
    100*((b-k)+x)=2200-100*k ∧ (test «rav-yosef-b-chiyya» «elisha» (b-k) (x+k)) := by
  simp [test,«rav-yosef-b-chiyya»,«elisha»] at * <;> grind

end Talmud.ElishaHundredGroups

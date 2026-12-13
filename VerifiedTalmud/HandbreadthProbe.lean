import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Shabbat 24:5:1. The incident is dated by Abba Saul ben Botnit. MODELING An opening qualifies at one handbreadth. For a measurement known only within bounds, test which conclusions are secure. -/
namespace Talmud.HandbreadthProbe
open Catalog

def testWords : List String := ["לֵידַע", "אִם", "יֵשׁ", "בַּגִּיגִית", "פּוֹתֵחַ", "טֶפַח", "אִם", "לָאו."]

def enough (period : Person) (unit width : Nat) := period = «abba-shaul-b-botnit» ∧ unit ≤ width
theorem certain (lo hi unit : Nat) (ordered : lo ≤ hi) :
    (∀ w, lo ≤ w → w ≤ hi → enough «abba-shaul-b-botnit» unit w) ↔ unit ≤ lo := by
  constructor
  · exact fun h => (h lo (by omega) ordered).2
  · exact fun h _ le _ => ⟨rfl,Nat.le_trans h le⟩
theorem unresolved (lo hi unit : Nat) :
    (∃ a b, lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi ∧
      ¬enough «abba-shaul-b-botnit» unit a ∧ enough «abba-shaul-b-botnit» unit b) ↔ lo < unit ∧ unit ≤ hi := by
  simp only [enough,true_and]
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    exact ⟨lo,hi,by omega⟩
theorem boundary (u : Nat) (pos : 0 < u) :
    enough «abba-shaul-b-botnit» u u ∧ ¬enough «abba-shaul-b-botnit» u (u-1) := by simp only [enough,true_and]; omega

end Talmud.HandbreadthProbe

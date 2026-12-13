import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:5:9. Rabbi Abbahu transmits Rabbi Yohanan’s reason for a blessing at the close of Yom Kippur.
MODEL: Compare a day from a through just before b with a rest interval from s through just before t. The test is full coverage for the stated rationale only. No general law of flames is inferred.
-/
namespace Talmud.RestedLightInterval
open Catalog

def test (v w : Person) (a b s t : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a<b ∧ s≤a ∧ b≤t)

theorem criterion (a b s t : Nat) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b s t) :
    b-a≤t-s ∧ (b-a=t-s ↔ s=a ∧ b=t) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b s t k : Nat) (q : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b s t) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b (s+k) (t-k) ↔ k≤min (a-s) (t-b) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RestedLightInterval

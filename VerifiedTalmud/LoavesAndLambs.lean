import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 14a:2-6. A gender correction makes Rabbi’s both refer to the two lambs, not loaves. Rabbi Meir can count half a permitting factor.
MODEL: Fix sufficient intent as to one loaf. Count the number of relevant lambs with that intent.
-/
namespace Talmud.LoavesAndLambs
open Catalog

def test (v : Person) (lambs : Nat) := lambs≤2 ∧ (if v=«rabi» then 2 else 1)≤lambs

theorem split (n : Nat) :
    (test «rabbi-meir» n ∧ ¬test «rabi» n) ↔ n=1 := by
  simp [test,«rabi»,«rabbi-meir»] at * <;> omega

theorem addOne (n : Nat) (h : test «rabbi-meir» n) :
    test «rabi» (n+1) ↔ ¬test «rabi» n := by
  simp [test,«rabi»,«rabbi-meir»] at * <;> omega

end Talmud.LoavesAndLambs

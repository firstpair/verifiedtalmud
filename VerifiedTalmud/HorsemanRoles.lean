import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 109b:11. One report places Rav Shimi bar Ashi in the helper role and the other assigns it to Elijah with Rav Shimi as recipient.
MODEL: In the two narrations hold the distance at three mil. Use a flag for Rav Shimi as recipient. The unqualified pronoun is read with the original rather than the translation’s Rav Ashi. No therapeutic claim.
-/
namespace Talmud.HorsemanRoles
open Catalog

def test (v : Person) (r : Prop) (d : Nat) := d=3 ∧ (v=«rav-shimi-b-ashi» ∧ ¬r ∨ v=«elijah» ∧ r)

theorem criterion (r : Prop) (d : Nat) :
    test «rav-shimi-b-ashi» r d ∨ test «elijah» r d ↔ d=3 := by
  simp [test,«rav-shimi-b-ashi»,«elijah»] at * <;> grind

theorem boundary (r : Prop) (d : Nat) (_h : test «rav-shimi-b-ashi» r d ∨ test «elijah» r d) :
    (test «rav-shimi-b-ashi» r d ↔ test «elijah» (¬r) d) ∧ ¬(test «rav-shimi-b-ashi» r d ∧ test «elijah» r d) := by
  simp [test,«rav-shimi-b-ashi»,«elijah»] at * <;> grind

end Talmud.HorsemanRoles

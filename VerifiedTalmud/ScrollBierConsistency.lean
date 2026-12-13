import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 25a:9. Rav Hisda invokes Rav Huna’s lifetime practice against placing a scroll on his bier.
MODEL: Represent the incident as excluding simultaneous occupancy by a seated person and the scroll. Apply the continuity principle only when the lifetime restriction is accepted. Use the last flag for the proposed posthumous arrangement.
-/
namespace Talmud.ScrollBierConsistency
open Catalog

def test (v w : Person) (s r c p : Prop) := v=«rav-chisda» ∧ w=«rav-huna» ∧ (¬(s ∧ r) ∧ (s ∧ ¬r ∧ c → ¬p))

theorem criterion (s r c p : Prop) (h : test «rav-chisda» «rav-huna» s r c p) (q : s) (k : c) :
    ¬r ∧ ¬p := by
  simp [test,«rav-chisda»,«rav-huna»] at * <;> grind

theorem boundary (s r c : Prop) :
    test «rav-chisda» «rav-huna» s r c True ∧ test «rav-chisda» «rav-huna» s r c False ↔ ¬s ∨ (¬r ∧ ¬c) := by
  simp [test,«rav-chisda»,«rav-huna»] at * <;> grind

end Talmud.ScrollBierConsistency

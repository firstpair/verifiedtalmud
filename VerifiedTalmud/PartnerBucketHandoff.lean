import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 51b:15. Rabbah and Rav Yosef transmit alternatives for when a partner’s responsibility ceases.
MODEL: Assume permission to use precedes delivery of the bucket. The flag selects the delivery requirement without assigning either reading to a named reporter.
-/
namespace Talmud.PartnerBucketHandoff
open Catalog

def test (v w : Person) (b : Prop) (u d t : Nat) := v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∧ (u≤d ∧ u≤t ∧ (b → d≤t))

theorem criterion (u d t : Nat) :
    test «rabbah-b-nachmani» «rav-yosef-b-chiyya» False u d t ∧ ¬test «rabbah-b-nachmani» «rav-yosef-b-chiyya» True u d t ↔ u≤t ∧ t<d := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (u d t : Nat) (q : test «rabbah-b-nachmani» «rav-yosef-b-chiyya» False u d t) :
    test «rabbah-b-nachmani» «rav-yosef-b-chiyya» True u d t ↔ d-u≤t-u := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.PartnerBucketHandoff

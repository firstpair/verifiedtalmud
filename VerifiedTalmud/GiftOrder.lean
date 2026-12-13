import VerifiedTalmud.Catalog

namespace Talmud.GiftOrder
open Catalog

/- SOURCE: Bava Batra 136a:10–13.
MODELING: In actual transfer instruments compare the order-sensitive reading proposed by Pappi with Huna son of Rav Yehoshua’s treatment of both orders. The separate memorandum is outside the comparison. -/

def wordingSufficient (p : Person) witnessFirst (phrase : Prop) :=
 (p=«rav-pappi» ∧ (¬witnessFirst ∨ phrase)) ∨ (p=«rav-huna-b-r-yehoshua» ∧ (True))

theorem contrast witnessFirst (phrase : Prop) : wordingSufficient «rav-huna-b-r-yehoshua» witnessFirst phrase ∧ ¬wordingSufficient «rav-pappi» witnessFirst phrase ↔ witnessFirst ∧ ¬phrase := by
  have ne : «rav-pappi» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold wordingSufficient; grind

theorem intersection witnessFirst (phrase : Prop) : wordingSufficient «rav-pappi» witnessFirst phrase ∧ wordingSufficient «rav-huna-b-r-yehoshua» witnessFirst phrase ↔ phrase ∨ ¬witnessFirst := by
  have ne : «rav-pappi» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold wordingSufficient; grind

end Talmud.GiftOrder

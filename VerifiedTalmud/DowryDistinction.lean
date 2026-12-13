import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:12:2. Hisda associates marriage with loss of dowry. Hiyya preserves the dowry when only one of marriage and maturity has occurred.
MODEL: Compare only the two mixed cases. Assess amounts still claimed, not eventual collection.
-/
namespace Talmud.DowryDistinction
open Catalog

def retained (v : Person) (married : Bool) (amount : Nat) :=
  if v=«rav-chisda» ∧ married then 0 else amount

theorem conflict (m : Bool) (a : Nat) :
    retained «rav-chisda» m a ≠ retained «rabbi-chiyya» m a ↔ m=true ∧ 0<a := by
  cases m <;> simp [retained,«rav-chisda»,«rabbi-chiyya»] <;> omega

theorem combined (a b : Nat) :
    retained «rabbi-chiyya» true a + retained «rabbi-chiyya» false b -
      (retained «rav-chisda» true a + retained «rav-chisda» false b) = a := by
  simp [retained,«rav-chisda»,«rabbi-chiyya»]

end Talmud.DowryDistinction

import VerifiedTalmud.Catalog

namespace Talmud.ThreeYearsPrepaid
open Catalog

/- SOURCE: Gittin 58b:10–11.
MODELING: Assume constant annual tax for Giddel's three years, use of the first year alone, and no reimbursement under Huna son of Yehoshua's answer. -/

def account (p : Person) (yearly : Nat) (prepaid : Nat) (used : Nat) (unrecovered : Nat) := p=«rav-huna-b-r-yehoshua» ∧ prepaid=3*yearly ∧ used=yearly ∧ used+unrecovered=prepaid

theorem unrecoveredPortion (yearly : Nat) (prepaid : Nat) (used : Nat) (unrecovered : Nat) : account «rav-huna-b-r-yehoshua» yearly prepaid used unrecovered → unrecovered=2*used ∧ 3*unrecovered=2*prepaid := by
  unfold account at *
  grind

theorem oneMoreYearInsufficient (yearly : Nat) (prepaid : Nat) (used : Nat) (unrecovered : Nat) : account «rav-huna-b-r-yehoshua» yearly prepaid used unrecovered → 0<yearly → unrecovered-yearly=yearly ∧ used+yearly<prepaid := by
  unfold account at *
  grind

end Talmud.ThreeYearsPrepaid

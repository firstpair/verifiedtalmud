import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 104a:10. Naḥman gives a proportional allowance, contrasted with Huna's nine-kav independence threshold in :9.
MODEL: Whole kor, surplus in half-kav. The tests concern different questions, land size and permissible deviation.
-/
namespace Talmud.SurplusStandards
open Catalog

def significant (v : Person) (k x : Nat) :=
  if v=«rav-huna» then 18≤x else v=«rav-nachman-b-yaakov» ∧ 15*k<x

theorem boundary (k : Nat) :
    significant «rav-huna» k 18 ∧ ¬significant «rav-nachman-b-yaakov» k 18 ↔ 2≤k := by
  simp [significant,«rav-huna»,«rav-nachman-b-yaakov»]; omega

theorem rangeGap (k x : Nat) :
    significant «rav-huna» k x ∧ ¬significant «rav-nachman-b-yaakov» k x ↔ 18≤x ∧ x≤15*k := by
  simp [significant,«rav-huna»,«rav-nachman-b-yaakov»]

end Talmud.SurplusStandards

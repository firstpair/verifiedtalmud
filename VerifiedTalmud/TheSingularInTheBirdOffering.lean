import VerifiedTalmud.Catalog
/-! 65a:5. The next paragraph contrasts the plural species in the previous verse with the singular object here. Compare a proposed minimum of two birds with permission to bring one. Treat the singular as permitting a single bird, without imposing an upper limit. Every quantity admitted under the proposed plural minimum remains admitted. -/
namespace Talmud.TheSingularInTheBirdOffering
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "(ויקרא", "א,", "טו)", "והקריבו", "מה", "ת\"ל"]

abbrev plural979 (n : Nat) := 2 ≤ n
abbrev singular979 (n : Nat) := 1 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 5).take 3 = ["והקריבו", "מה", "ת\"ל"]) ∧
    (singular979 n ∧ ¬ plural979 n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold singular979 plural979
  omega

theorem consequence (n : Nat) :
    ((words.drop 5).take 1 = ["והקריבו"]) ∧
    (plural979 n → singular979 n ∧ singular979 (n - 1)) := by
  refine ⟨by decide, ?_⟩
  unfold singular979 plural979
  omega

end Talmud.TheSingularInTheBirdOffering

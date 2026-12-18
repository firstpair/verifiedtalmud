import VerifiedTalmud.Catalog
/-! 97b:5. The coins’ origin and where they now are. Permitted. -/
namespace Talmud.CoinsHereAndInBabylonia
open Catalog

def words : List String := ["ת\"ש", "אין", "מחללין", "על", "מעות", "של", "כאן", "והן", "בבבל", "ושל", "בבל", "והן", "כאן", "של", "בבל", "והן", "בבבל", "מחללין", "קתני", "מיהת", "אין", "מחללין", "על", "מעות", "של", "כאן", "והן", "בבבל", "אע\"ג", "דסופו", "למיסק", "להתם"]

abbrev desacralize2989 (coinPlace ownerPlace : String) : Bool := coinPlace == ownerPlace

theorem textualCase  :
    ((words.drop 1).take 8 = ["אין", "מחללין", "על", "מעות", "של", "כאן", "והן", "בבבל"]) ∧
    (desacralize2989 "Israel" "Babylonia" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["של", "בבל", "והן", "בבבל", "מחללין"]) ∧
    (desacralize2989 "Babylonia" "Babylonia" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoinsHereAndInBabylonia

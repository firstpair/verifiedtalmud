import VerifiedTalmud.Catalog
/-! 17a:5. In the proposed distinction for Rav Huna, two thirty-day periods beginning one day apart differ at the far end. On the proposed reading identical starting days leave no extra day for the second vow to take effect. -/
namespace Talmud.HunaAndOverlappingNaziriteDeclarations
open Catalog

def words : List String := ["ולרב", "הונא", "אדתנא", "אין", "שבועה", "בתוך", "שבועה", "ליתני", "יש", "נדר", "בתוך", "נדר", "ואין", "נדר", "בתוך", "נדר", "הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "יש", "נדר", "בתוך", "נדר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום"]

abbrev additional131 (secondStart : Nat) := 30 < secondStart + 30

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["ולרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 16).take 10 = ["הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "יש", "נדר", "בתוך", "נדר"]) ∧
    (additional131 1 ∧ 1 + 30 - 30 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 6 = ["הריני", "נזיר", "היום", "הריני", "נזיר", "היום"]) ∧
    (¬ additional131 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaAndOverlappingNaziriteDeclarations

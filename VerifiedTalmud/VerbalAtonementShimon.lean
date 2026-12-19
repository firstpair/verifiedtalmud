import VerifiedTalmud.Catalog
/-! 40b:3. Says. Verbal. -/
namespace Talmud.VerbalAtonementShimon
open Catalog

def words : List String := ["ר'", "שמעון", "אומר", "לכפר", "עליו", "בכפרת", "דברים", "הכתוב", "מדבר"]

abbrev verbal5297 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ר'", "שמעון", "אומר"]) ∧
    (verbal5297 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["לכפר", "עליו", "בכפרת", "דברים", "הכתוב", "מדבר"]) ∧
    (verbal5297 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerbalAtonementShimon

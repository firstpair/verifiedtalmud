import VerifiedTalmud.Catalog
/-! 77b:10. Asked. This case. -/
namespace Talmud.RavaSaidItOfThisCase
open Catalog

def words : List String := ["והא", "אמרה", "רבא", "מעיקרא", "כי", "אמרה", "רבא", "אהאי", "מעשה", "אמרה:"]

abbrev case4600 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["והא", "אמרה", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["והא", "אמרה", "רבא", "מעיקרא"]) ∧
    (case4600 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["אהאי", "מעשה", "אמרה:"]) ∧
    (case4600 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaSaidItOfThisCase

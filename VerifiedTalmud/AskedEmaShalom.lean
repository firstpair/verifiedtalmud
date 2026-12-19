import VerifiedTalmud.Catalog
/-! 20a:14. They asked. Ema Shalom, why. -/
namespace Talmud.AskedEmaShalom
open Catalog

def words : List String := ["ורמינהו", "שאלו", "את", "אימא", "שלום", "מפני", "מה"]

abbrev asked4952 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ema-shalom» then decide ((words.drop 3).take 2 = ["אימא", "שלום"]) else
  false

theorem textualCase  :
    (inPassage «ema-shalom» = true ∧
     (words.drop 0).take 3 = ["ורמינהו", "שאלו", "את"]) ∧
    (asked4952 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ema-shalom» = true ∧
     (words.drop 3).take 4 = ["אימא", "שלום", "מפני", "מה"]) ∧
    (asked4952 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskedEmaShalom

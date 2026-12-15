import VerifiedTalmud.Catalog
/-! 81b:26. The first flag says the baraita’s wording is precise, the second that it matches the view just stated. Rav Ashi says the baraita is also precise in this way. Same flags. Rav Ashi; without a precise wording the baraita would not support the view. -/
namespace Talmud.RavAshiFindsTheBaraitaPrecise
open Catalog

def words : List String := ["אמר", "רב", "אשי", "מתניתא", "נמי", "דיקא"]

abbrev supports (wordingPrecise matchesView : Bool) : Bool := wordingPrecise && matchesView

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 3 = ["מתניתא", "נמי", "דיקא"]) ∧
    (supports true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אשי"]) ∧
    (supports false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavAshiFindsTheBaraitaPrecise

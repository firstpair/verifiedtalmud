import VerifiedTalmud.Catalog
/-! 15a:5–6. The flag marks Rav Ashi’s view; the number is the time elapsed, 1 for reaching to examine herself, 2 for descending and wiping. For Rav Ḥisda he is pure after time 1. For Rav Ashi she would still render him impure at time 1, yet the Rabbis declare him pure. -/
namespace Talmud.ClothInHandAfterIntercourse
open Catalog

def paragraph5 : List String := ["בשלמא", "לרב", "חסדא", "היינו", "דמטהרי", "רבנן"]
def paragraph6 : List String := ["אלא", "לרב", "אשי", "אמאי", "מטהרי", "רבנן"]

def words : List String := paragraph5 ++ paragraph6
abbrev pureAfter (ashiView : Bool) (elapsed : Nat) : Bool := if ashiView then decide (elapsed ≥ 2) else decide (elapsed ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["לרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["בשלמא", "לרב", "חסדא", "היינו", "דמטהרי", "רבנן"]) ∧
    (pureAfter false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["אלא", "לרב", "אשי", "אמאי", "מטהרי", "רבנן"]) ∧
    (pureAfter true 1 = false ∧ pureAfter true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClothInHandAfterIntercourse

import VerifiedTalmud.Catalog
/-! 86b:1. The first flag marks an object already in the world, the second a prohibition that acts like the intrinsic sanctity of the object. A konam is like intrinsic sanctity, so it takes effect even on what is not yet in the world. Only a declaration that neither concerns an existing object nor acts like intrinsic sanctity fails. Rav Ashi adds that this follows Rava’s ruling on konamot. -/
namespace Talmud.KonamotLikeIntrinsicSanctity
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "שאני", "קונמות", "דכי", "קדושת", "הגוף", "דמי", "וכדרבא"]

abbrev takesEffect (existsNow intrinsicLike : Bool) := existsNow || intrinsicLike

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 10).take 1 = ["וכדרבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["שאני", "קונמות", "דכי", "קדושת", "הגוף", "דמי"]) ∧
    (takesEffect e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אלא", "אמר", "רב", "אשי", "שאני", "קונמות"]) ∧
    (takesEffect e i = false ↔ (e = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.KonamotLikeIntrinsicSanctity

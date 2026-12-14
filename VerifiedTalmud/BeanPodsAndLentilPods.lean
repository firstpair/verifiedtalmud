import VerifiedTalmud.Catalog
/-! 119b:7–8. The first flag marks lentil pods, the second a pod that one wants to handle with the seed. Bean pods are pure; lentil pods are impure because one wants them with the seed. He speaks of the stalk, which joins as a handle, and reads “because he wants their handling” as their use. Where nobody wants that use the pod stays pure. -/
namespace Talmud.BeanPodsAndLentilPods
open Catalog

def paragraph7 : List String := ["תא", "שמע", "רבי", "אלעזר", "בן", "עזריה", "מטהר", "בשל", "פול", "ומטמא", "בשל", "קטנית", "מפני", "שרוצה", "במשמישן"]
def paragraph8 : List String := ["אמר", "רב", "אחא", "בריה", "דרבא", "בקולחא", "ומשום", "יד", "ומאי", "במשמישן", "בתשמישן"]

def words : List String := paragraph7 ++ paragraph8
abbrev podImpure (lentil wantsToUse : Bool) := lentil && wantsToUse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 2).take 4 = ["רבי", "אלעזר", "בן", "עזריה"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 16).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 6).take 6 = ["מטהר", "בשל", "פול", "ומטמא", "בשל", "קטנית"]) ∧
    (podImpure false w = false ∧ podImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 20).take 3 = ["בקולחא", "ומשום", "יד"]) ∧
    (podImpure l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BeanPodsAndLentilPods

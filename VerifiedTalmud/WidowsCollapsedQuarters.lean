import VerifiedTalmud.Catalog
/-! 103a:16–17. The first flag marks collapsed quarters, the second quarters mortgaged to her. The heirs must keep her in the quarters while they stand, but need not rebuild them. Count each way to rebuild that the baraita allows: neither the heirs’ obligation nor her own offer applies, so none remain. -/
namespace Talmud.WidowsCollapsedQuarters
open Catalog

def paragraph16 : List String := ["אמר", "אביי", "נקיטינן", "מדור", "אלמנה", "שנפל", "אין", "היורשין", "חייבין", "לבנותו"]
def paragraph17 : List String := ["תניא", "נמי", "הכי", "מדור", "אלמנה", "שנפל", "אין", "היורשין", "חייבין", "לבנותו", "ולא", "עוד", "אלא", "אפילו", "היא", "אומרת", "הניחוני", "ואבננו", "משלי", "אין", "שומעין", "לה"]

def words : List String := paragraph16 ++ paragraph17
abbrev heirsMustRebuild (collapsed mortgaged : Bool) := mortgaged && !collapsed
abbrev rebuildOptions (heirsObligated widowMay : Bool) : Nat := (if heirsObligated then 1 else 0) + (if widowMay then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "נקיטינן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["מדור", "אלמנה", "שנפל", "אין", "היורשין", "חייבין", "לבנותו"]) ∧
    (heirsMustRebuild true m = false ∧ heirsMustRebuild false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 9 = ["אפילו", "היא", "אומרת", "הניחוני", "ואבננו", "משלי", "אין", "שומעין", "לה"]) ∧
    (rebuildOptions false false = 0 ∧ rebuildOptions true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowsCollapsedQuarters

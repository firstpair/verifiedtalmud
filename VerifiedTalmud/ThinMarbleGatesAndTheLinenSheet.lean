import VerifiedTalmud.Catalog
/-! 31b:1–2. The Temple gates were of marble and built of minimal thickness, less than a cubit, so it is not counted. The flag marks whether the thickness reaches a cubit. So that the High Priest is aware that the day’s service is in linen garments, as Rav Kahana said elsewhere; plain Rav Kahana is left unnamed by convention. The first flag is the service of the day; the second that he is reminded of it. -/
namespace Talmud.ThinMarbleGatesAndTheLinenSheet
open Catalog

def paragraph1 : List String := ["והא", "איכא", "אמה", "תקרה", "ואמה", "מעזיבה", "שערים", "דבית", "המקדש", "כיון", "דשישא", "נינהו", "במשהו", "עבדי", "להו", "והא", "איכא", "האיך", "משהו", "כיון", "דלא", "הואי", "אמתא", "לא", "חשיב", "לה"]
def paragraph2 : List String := ["פרסו", "סדין", "של", "בוץ", "וכו'", "מאי", "שנא", "של", "בוץ", "כדאמר", "רב", "כהנא", "כדי", "שיכיר", "שעבודת", "היום", "בבגדי", "בוץ", "הכא", "נמי", "שיכיר", "שעבודת", "היום", "בבגדי", "בוץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev heightCounted (thickness : Nat) (cubit : Bool) : Nat := if cubit then thickness else 0
abbrev linenSheet (dayService awareness : Bool) : Bool := dayService && awareness

theorem textualCase (c : Bool) :
    ((words.drop 9).take 6 = ["כיון", "דשישא", "נינהו", "במשהו", "עבדי", "להו"]) ∧
    ((heightCounted 1 c = 0) = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    ((words.drop 38).take 6 = ["כדי", "שיכיר", "שעבודת", "היום", "בבגדי", "בוץ"]) ∧
    (linenSheet true true = true ∧ linenSheet d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThinMarbleGatesAndTheLinenSheet

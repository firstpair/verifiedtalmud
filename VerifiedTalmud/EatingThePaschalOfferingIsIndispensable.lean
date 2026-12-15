import VerifiedTalmud.Catalog
/-! 100b:7. The first flag says the offering is a Paschal offering, the second that eating it is indispensable. Eating the Paschal offering is indispensable, so the leniency is for it alone. The first flag says he gathered the bones after sunset, the second that the offering is a Paschal offering. For other offerings the loss after sunset stands; for the Paschal offering it does not. -/
namespace Talmud.EatingThePaschalOfferingIsIndispensable
open Catalog

def words : List String := ["לאחר", "שקה\"ח", "מאי", "דהוה", "הוה", "אלא", "ש\"מ", "אכילת", "פסחים", "מעכבא"]

abbrev leniency (paschal eatingIndispensable : Bool) : Bool := paschal && eatingIndispensable
abbrev fixedAfterSunset (gatheredAfterSunset paschal : Bool) : Bool := gatheredAfterSunset && !paschal

theorem textualCase (i : Bool) :
    ((words.drop 7).take 3 = ["אכילת", "פסחים", "מעכבא"]) ∧
    (leniency true true = true ∧ leniency false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    ((words.drop 2).take 4 = ["מאי", "דהוה", "הוה", "אלא"]) ∧
    (fixedAfterSunset true false = true ∧ fixedAfterSunset true true = false ∧ fixedAfterSunset false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EatingThePaschalOfferingIsIndispensable

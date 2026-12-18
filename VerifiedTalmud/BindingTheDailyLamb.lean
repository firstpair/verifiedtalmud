import VerifiedTalmud.Catalog
/-! 30b:13. The flag says whether all four legs were tied together; they bound each hind leg to its foreleg instead. The pair gives the facing of the lamb and of the slaughterer; both face west. -/
namespace Talmud.BindingTheDailyLamb
open Catalog

def words : List String := ["מתני׳", "לא", "היו", "כופתין", "את", "הטלה", "אלא", "מעקידין", "אותו", "מי", "שזכו", "באברים", "אוחזין", "בו", "וכך", "היה", "עקידתו", "ראשו", "לדרום", "ופניו", "למערב", "והשוחט", "עומד", "במזרח", "ופניו", "למערב"]

abbrev bound2371 (allFourTogether : Bool) : Bool := !allFourTogether
abbrev facing2371 : String × String := ("west","west")

theorem textualCase  :
    ((words.drop 1).take 8 = ["לא", "היו", "כופתין", "את", "הטלה", "אלא", "מעקידין", "אותו"]) ∧
    (bound2371 false = true ∧ bound2371 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 9 = ["ראשו", "לדרום", "ופניו", "למערב", "והשוחט", "עומד", "במזרח", "ופניו", "למערב"]) ∧
    (facing2371.1 = facing2371.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BindingTheDailyLamb

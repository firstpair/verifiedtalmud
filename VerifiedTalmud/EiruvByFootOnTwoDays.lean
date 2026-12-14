import VerifiedTalmud.Catalog
/-! 38a:14. The first flag records that the eiruv was eaten on the first day, the second follows Rabbi. An eiruv by one’s feet is not eaten. In Rabbi’s view it no longer serves for the second day; Rabbi Yehuda’s answer begins in the next paragraph and is not modelled. -/
namespace Talmud.EiruvByFootOnTwoDays
open Catalog

def words : List String := ["ת\"ר", "עירב", "ברגליו", "ביום", "ראשון", "מערב", "ברגליו", "ביום", "שני", "נאכל", "עירובו", "ביום", "ראשון", "אין", "יוצא", "עליו", "ביום", "שני", "דברי", "רבי"]

abbrev mayGoOutOnSecondDay (eatenOnFirstDay rabbiView : Bool) := !(eatenOnFirstDay && rabbiView)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 18).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 8 = ["עירב", "ברגליו", "ביום", "ראשון", "מערב", "ברגליו", "ביום", "שני"]) ∧
    (mayGoOutOnSecondDay false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 9 = ["נאכל", "עירובו", "ביום", "ראשון", "אין", "יוצא", "עליו", "ביום", "שני"]) ∧
    (mayGoOutOnSecondDay true true = false ∧ mayGoOutOnSecondDay false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EiruvByFootOnTwoDays

import VerifiedTalmud.Catalog
import VerifiedTalmud.OpportunityBeforeNightfall
/-! 77b:1. Reish Lakish attributes continuing redeemability to Rabbi Shimon. Import the distinction between completion and readiness from 76b and set readiness true for this case. Compare actual performance with the imported readiness rule for this inference alone. -/
namespace Talmud.HeiferOnItsPyre
open Catalog

def words : List String := ["ואמר", "ריש", "לקיש", "אומר", "היה", "רבי", "שמעון", "פרה", "נפדית", "ע\"ג", "מערכתה", "אלמא", "כל", "העומד", "לפדות", "כפדוי", "דמי"]

abbrev deemed := Talmud.OpportunityBeforeNightfall.treated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 8 = ["אומר", "היה", "רבי", "שמעון", "פרה", "נפדית", "ע\"ג", "מערכתה"]) ∧
    (deemed d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 6 = ["אלמא", "כל", "העומד", "לפדות", "כפדוי", "דמי"]) ∧
    (deemed d r ≠ d ↔ d = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.HeiferOnItsPyre

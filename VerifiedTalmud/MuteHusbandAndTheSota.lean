import VerifiedTalmud.Catalog
/-! 27b:1. The first flag marks a mute woman, the second a mute husband. A mute woman does not drink, since she must say “Amen, amen”. The flags are as above. Mar bar Rav Ashi says that likewise a mute husband does not have her drink. -/
namespace Talmud.MuteHusbandAndTheSota
open Catalog

def words : List String := ["(במדבר", "ה,", "יח)", "והעמיד", "הכהן", "את", "האשה", "לפני", "ה'", "ונתן", "על", "כפיה", "כך", "הוא", "אם", "היה", "חיגר", "או", "גידם", "לא", "היה", "משקה", "מר", "בר", "רב", "אשי", "אמר", "כשם", "שאילמת", "לא", "היתה", "שותה", "דכתיב", "(במדבר", "ה,", "כב)", "ואמרה", "האשה", "אמן", "אמן", "כך", "הוא", "אם", "היה", "אילם", "לא", "היה", "משקה"]

abbrev drinks (womanMute husbandMute : Bool) : Bool := !womanMute && !husbandMute

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 22).take 5 = ["מר", "בר", "רב", "אשי", "אמר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 27).take 5 = ["כשם", "שאילמת", "לא", "היתה", "שותה"]) ∧
    (drinks true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (x : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 40).take 8 = ["כך", "הוא", "אם", "היה", "אילם", "לא", "היה", "משקה"]) ∧
    (drinks false true = false ∧ drinks false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MuteHusbandAndTheSota

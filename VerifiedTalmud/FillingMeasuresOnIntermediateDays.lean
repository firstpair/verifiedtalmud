import VerifiedTalmud.Catalog
/-! 29a:3. The flags mark the intermediate days and Abba Shaul’s view: there too, to let the measures drain clear. The flags mark a weekday and the Sages’ view: even on weekdays, so that the measures drain fully. -/
namespace Talmud.FillingMeasuresOnIntermediateDays
open Catalog

def words : List String := ["אבא", "שאול", "אומר", "אף", "במועד", "עושה", "כן", "מפני", "ברורי", "המדות", "וחכמים", "אומרים", "אף", "בחול", "עושה", "כן", "מפני", "מצוי", "המדות:"]

abbrev fillsOn (intermediate abbaShaul : Bool) := !intermediate || abbaShaul
abbrev sagesFill (weekday sagesView : Bool) := !weekday || sagesView

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 0).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 3).take 7 = ["אף", "במועד", "עושה", "כן", "מפני", "ברורי", "המדות"]) ∧
    (fillsOn true true = true ∧ fillsOn false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 10).take 8 = ["וחכמים", "אומרים", "אף", "בחול", "עושה", "כן", "מפני", "מצוי"]) ∧
    (sagesFill true true = true ∧ sagesFill false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FillingMeasuresOnIntermediateDays

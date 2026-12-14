import VerifiedTalmud.Catalog
/-! 81b:14–15. The first flag marks witnesses who saw the killing together, the second a forewarning. Rav: the testimony was disjointed; Shmuel: there was no forewarning. Either defect prevents execution, so the court uses the chamber. The witnesses contradicted each other in the peripheral examinations but not in the essential interrogations. Contradiction in the interrogations would void the testimony altogether; contradiction only in the examinations leads to the chamber. -/
namespace Talmud.ChamberWithoutJointTestimony
open Catalog

def paragraph14 : List String := ["גמ׳", "מנא", "ידעינן", "אמר", "רב", "בעדות", "מיוחדת", "ושמואל", "אמר", "שלא", "בהתראה"]
def paragraph15 : List String := ["ורב", "חסדא", "אמר", "אבימי", "כגון", "דאיתכחוש", "בבדיקות", "ולא", "איתכחוש", "בחקירות", "כדתנן", "מעשה", "ובדק", "בן", "זכאי", "בעוקצי", "תאנים:"]

def words : List String := paragraph14 ++ paragraph15
abbrev executable (joint forewarned : Bool) : Bool := joint && forewarned
abbrev chamberCase (chakirotBroken bedikotBroken : Bool) : Bool := !chakirotBroken && bedikotBroken

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["ושמואל", "אמר"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 2 = ["ורב", "חסדא"]) else
  if p = «avimi» then decide ((words.drop 13).take 2 = ["אמר", "אבימי"]) else
  false

theorem textualCase (j f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 5).take 6 = ["בעדות", "מיוחדת", "ושמואל", "אמר", "שלא", "בהתראה"]) ∧
    (executable false f = false ∧ executable j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases f <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 16).take 5 = ["דאיתכחוש", "בבדיקות", "ולא", "איתכחוש", "בחקירות"]) ∧
    (chamberCase false true = true ∧ chamberCase true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChamberWithoutJointTestimony

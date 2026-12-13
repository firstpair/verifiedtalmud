import VerifiedTalmud.Catalog
/-! 17a:10. Consider only the restrictions in this teaching on haircutting and laundering. The flags mark the two groups and the exception. The text applies the same exception to both groups. Compare each single membership with the combined case. -/
namespace Talmud.YohananWatchException
open Catalog

def words : List String := ["אנשי", "משמר", "ואנשי", "מעמד", "אסורים", "לספר", "ולכבס", "ובחמישי", "מותרין", "מפני", "כבוד", "השבת:", "מאי", "טעמא", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "כדי", "שלא", "יכנסו", "למשמרתם", "כשהן", "מנוולין"]

abbrev barred (watch station fifth : Bool) := (watch = true ∨ station = true) ∧ fifth = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 15).take 1 = ["רבה"]) else
  false

theorem textualCase (watch station : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 4 = ["אנשי", "משמר", "ואנשי", "מעמד"] ∧
     (words.drop 7).take 2 = ["ובחמישי", "מותרין"]) ∧
    ((barred watch station false ∧ ¬ barred watch station true) ↔ watch = true ∨ station = true) := by
  refine ⟨by decide, ?_⟩
  cases watch <;> cases station <;> decide

theorem consequence (fifth : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 7).take 5 = ["ובחמישי", "מותרין", "מפני", "כבוד", "השבת:"] ∧
     (words.drop 19).take 3 = ["אמר", "ר'", "יוחנן"]) ∧
    (barred true true fifth ↔ barred true false fifth ∧ barred false true fifth) := by
  refine ⟨by decide, ?_⟩
  cases fifth <;> decide

end Talmud.YohananWatchException

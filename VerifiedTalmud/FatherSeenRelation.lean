import VerifiedTalmud.Catalog
/-! 21b:13. The flags mark a woman raped by the father and a woman seduced by him. Rav Giddel reports the reason in the name of Rav. Each case alone is covered. -/
namespace Talmud.FatherSeenRelation
open Catalog

def words : List String := ["ר'", "יהודה", "אוסר", "באנוסת", "אביו", "ובמפותת", "אביו", "ואמר", "רב", "גידל", "אמר", "רב", "מאי", "טעמא", "דר'", "יהודה", "דכתיב", "(דברים", "כג,", "א)", "לא", "יקח", "איש", "את", "אשת", "אביו", "ולא", "יגלה", "(את)", "כנף", "אביו", "כנף", "שראה", "אביו", "לא", "יגלה"]

abbrev forbidden (raped seduced : Bool) := raped || seduced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rav-giddel» then decide ((words.drop 9).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["גידל", "אמר", "רב"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["אוסר", "באנוסת", "אביו", "ובמפותת", "אביו"]) ∧
    (forbidden r s = false ↔ r = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 5 = ["כנף", "שראה", "אביו", "לא", "יגלה"]) ∧
    (forbidden true s = true ∧ forbidden r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.FatherSeenRelation

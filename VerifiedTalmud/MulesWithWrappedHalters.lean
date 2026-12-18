import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:12. The flags record a halter wrapped around the animal and a halter by which it is led. The report shows the first is enough. The second form, leading by the halter, comes from the wider discussion and is an assumption of this model. -/
namespace Talmud.MulesWithWrappedHalters
open Catalog

def words : List String := ["ת\"ש", "כי", "אתא", "רב", "שמואל", "בר", "יהודה", "א\"ר", "חנינא", "מולאות", "של", "בית", "רבי", "יוצאות", "באפסריהן", "כרוכים", "בשבת"]

abbrev goesOut (wrapped led : Bool) := wrapped || led

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 4).take 3 = ["שמואל", "בר", "יהודה"]) else
  if p = «rabi» then decide ((words.drop 11).take 2 = ["בית", "רבי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 8).take 1 = ["חנינא"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 8 = ["מולאות", "של", "בית", "רבי", "יוצאות", "באפסריהן", "כרוכים", "בשבת"]) ∧
    (goesOut true l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w l : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 1).take 6 = ["כי", "אתא", "רב", "שמואל", "בר", "יהודה"]) ∧
    (goesOut w l = false ↔ w = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.MulesWithWrappedHalters

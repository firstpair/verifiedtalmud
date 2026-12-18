import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37b:21. The first flag marks Rav’s view, the second bleeding in the days fit for ziva. The first speaker is written א"ר לוי; whether he is Rabbi Levi or Levi, Rav’s colleague, is not settled, and he is not linked. Rav Adda bar Ahava, who comments, has two catalog entries and is not linked. Rav extends it to the days fit for counting the clean days of a zava, the first flag true. -/
namespace Talmud.BirthDaysThatPurifyFromZiva
open Catalog

def words : List String := ["א\"ר", "לוי", "אין", "הולד", "מטהר", "אלא", "ימים", "הראויין", "להיות", "בהן", "זבה", "ורב", "אמר", "אפי'", "בימים", "הראויין", "לספירת", "זבה", "אמר", "רב", "אדא", "בר", "אהבה", "ולטעמיה", "דרב"]

abbrev purifies (ravView zivaDays : Bool) := zivaDays || ravView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 2 = ["ורב", "אמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 0).take 2 = ["א\"ר", "לוי"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((words.drop 19).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (participant «rabbi-levi» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 2).take 9 = ["אין", "הולד", "מטהר", "אלא", "ימים", "הראויין", "להיות", "בהן", "זבה"]) ∧
    (purifies false true = true ∧ purifies false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (z : Bool) :
    (participant «rabbi-levi» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 11).take 7 = ["ורב", "אמר", "אפי'", "בימים", "הראויין", "לספירת", "זבה"]) ∧
    (purifies true z = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.BirthDaysThatPurifyFromZiva

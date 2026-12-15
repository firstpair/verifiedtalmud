import VerifiedTalmud.Catalog
/-! 73b:7–8. Abaye points to the mishna concerning one woman. The pair records the objector and the sage whose explanation is reformulated. The renewed marriage resembles two cases. In the simple case all agree that no bill is needed. The flag marks the two episodes described in the edition. -/
namespace Talmud.OneWomanInTwoEpisodes
open Catalog

def paragraph7 : List String := ["אמר", "(ליה)", "אביי", "והא", "מתניתין", "דטעות", "אשה", "אחת", "היא", "וקמותבינן", "תיובתא", "מיניה"]
def paragraph8 : List String := ["אלא", "[אי", "אתמר", "הכי", "אתמר]", "אמר", "רבה", "מחלוקת", "בטעות", "אשה", "אחת", "כעין", "שתי", "נשים", "אבל", "בטעות", "אשה", "אחת", "גרידתא", "דברי", "הכל", "אינה", "צריכה", "הימנו", "גט"]

def words : List String := paragraph7 ++ paragraph8
abbrev disputed (twoEpisodes : Bool) := twoEpisodes
abbrev interpretation : Person × Person := («abaye»,«rabbah-b-nachmani»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["אמר", "(ליה)", "אביי"] ∧
     (words.drop 5).take 4 = ["דטעות", "אשה", "אחת", "היא"]) ∧
    (interpretation = («abaye»,«rabbah-b-nachmani»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 7 = ["מחלוקת", "בטעות", "אשה", "אחת", "כעין", "שתי", "נשים"] ∧
     (words.drop 31).take 6 = ["דברי", "הכל", "אינה", "צריכה", "הימנו", "גט"]) ∧
    (disputed true = true ∧ disputed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWomanInTwoEpisodes

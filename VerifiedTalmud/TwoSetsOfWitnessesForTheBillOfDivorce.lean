import VerifiedTalmud.Catalog
/-! 31a:9–10. The first flag marks two sets of witnesses who contradict each other, the second a single set whose testimony is itself unclear. With two sets the doubt is of Torah law. Rabba is taken to be Rabbah bar Naḥmani and Rav Yosef the catalog’s Rav Yosef. The flags are as before. Like betrothal, divorce here is a case of one set of witnesses, and the doubt is rabbinic. -/
namespace Talmud.TwoSetsOfWitnessesForTheBillOfDivorce
open Catalog

def paragraph9 : List String := ["הא", "איתמר", "עלה", "רבה", "ורב", "יוסף", "דאמרי", "תרווייהו", "הכא", "בשתי", "כיתי", "עדים", "עסקינן", "אחת", "אומרת", "קרוב", "לה", "ואחת", "אומרת", "קרוב", "לו", "דהוה", "ליה", "ספיקא", "דאורייתא", "ומתניתין", "דהכא", "בכת", "אחת", "דה\"ל", "ספיקא", "דרבנן"]
def paragraph10 : List String := ["וממאי", "דמתניתין", "דהכא", "בכת", "אחת", "דומיא", "דקדושין", "מה", "קדושין", "בכת", "אחת", "אף", "גרושין", "בכת", "אחת", "וקדושין", "גופייהו", "ממאי", "דבכת", "אחת", "דלמא", "בב'", "כיתי", "עדים", "אי", "בב'", "כיתי", "עדים", "תתייבם", "ואין", "בכך", "כלום"]

def words : List String := paragraph9 ++ paragraph10
abbrev torahLevelDoubt (twoSets singleAmbiguousSet : Bool) : Bool := twoSets && !singleAmbiguousSet

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 3 = ["ורב", "יוסף", "דאמרי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 5 = ["הכא", "בשתי", "כיתי", "עדים", "עסקינן"]) ∧
    (torahLevelDoubt t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 39).take 8 = ["מה", "קדושין", "בכת", "אחת", "אף", "גרושין", "בכת", "אחת"]) ∧
    (torahLevelDoubt t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoSetsOfWitnessesForTheBillOfDivorce

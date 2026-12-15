import VerifiedTalmud.Catalog
/-! 142a:3–5. The first flag marks that the fetus acquired the estate, the second that the plunderers’ hold was weak from the start. Rav Sheshet reasons that the first seizure did not count because the fetus had acquired the estate. The flags are as before. Rava answers that their hold was weak from the start, so the first seizure fails even if a fetus does not acquire. Abaye’s answer, that inheritance comes of itself, is not modeled. -/
namespace Talmud.FetusAcquiresTheConvertsEstate
open Catalog

def paragraph3 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "גר", "שמת", "ובזבזו", "ישראל", "נכסיו", "ושמעו", "שיש", "לו", "בן", "או", "שהיתה", "אשתו", "מעוברת", "חייבין", "להחזיר", "החזירו", "הכל", "ואחר", "כך", "שמעו", "שמת", "בנו", "או", "שהפילה", "אשתו", "החזיק", "בשניה", "קנה", "ובראשונה", "לא", "קנה"]
def paragraph4 : List String := ["ואי", "סלקא", "דעתך", "עובר", "לא", "קני", "למה", "להו", "אחזוקי", "בשניה", "הא", "אחזיקו", "להו", "חדא", "זימנא"]
def paragraph5 : List String := ["אמר", "אביי", "ירושה", "הבאה", "מאיליה", "שאני", "רבא", "אמר", "שאני", "התם", "דרפוי", "מרפיאן", "בידייהו", "מעיקרא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev firstSeizureCounts (fetusAcquired weakHold : Bool) : Bool := !fetusAcquired && !weakHold

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «abaye» then decide ((words.drop 53).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 59).take 3 = ["רבא", "אמר", "שאני"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["החזיק", "בשניה", "קנה", "ובראשונה", "לא", "קנה"]) ∧
    (firstSeizureCounts true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 63).take 4 = ["דרפוי", "מרפיאן", "בידייהו", "מעיקרא"]) ∧
    (firstSeizureCounts f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FetusAcquiresTheConvertsEstate

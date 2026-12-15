import VerifiedTalmud.Catalog
/-! 7a:18–19. The first flag says the inference runs from the lenient case to the strict one, the second that it is obvious. Rava answers that what holds from lenient to strict holds all the more the other way, so it need not be stated. Same flags. The Gemara turns to Rava’s own statement about roofing over an alleyway with a side post; the reply in ¶18 is his. -/
namespace Talmud.FromLenientToStringentAFortiori
open Catalog

def paragraph18 : List String := ["ההוא", "לא", "אצטריכא", "ליה", "השתא", "מקילתא", "לחמירתא", "אמרינן", "מחמירתא", "לקילתא", "לא", "כל", "שכן"]
def paragraph19 : List String := ["גופא", "אמר", "רבא"]

def words : List String := paragraph18 ++ paragraph19
abbrev needsStating (fromLenientToStrict obvious : Bool) : Bool := fromLenientToStrict && !obvious

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["מקילתא", "לחמירתא", "אמרינן", "מחמירתא", "לקילתא", "לא", "כל", "שכן"]) ∧
    (needsStating false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["גופא", "אמר", "רבא"]) ∧
    (needsStating true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FromLenientToStringentAFortiori

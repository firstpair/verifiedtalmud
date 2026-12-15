import VerifiedTalmud.Catalog
/-! 42b:5–6. The flags mark that Rabbi Meir’s view is followed and that the animal was flayed. The tanna follows Rabbi Meir (written ר״מ), who deems it kosher. The flags mark that the ruling is an individual’s view and that the animal is a tereifa by it. The gallbladder is taught by Rabbi Yosei son of Rabbi Yehuda alone, so the tanna removed it. -/
namespace Talmud.FlayedAnimalAndTheGallbladder
open Catalog

def paragraph5 : List String := ["והאיכא", "גלודה", "סבר", "לה", "כר\"מ", "דמכשיר"]
def paragraph6 : List String := ["והא", "איכא", "חרותא", "מרה", "מאן", "קתני", "לה", "ר'", "יוסי", "ברבי", "יהודה", "אפיק", "מרה", "ועייל", "חרותא"]

def words : List String := paragraph5 ++ paragraph6
abbrev kosherFlayed (meirView flayed : Bool) : Bool := meirView || !flayed
abbrev listedInMishna (individualView tereifa : Bool) : Bool := tereifa && !individualView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["כר\"מ"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 14).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 2 = ["והאיכא", "גלודה"]) ∧
    (kosherFlayed true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 17).take 4 = ["אפיק", "מרה", "ועייל", "חרותא"]) ∧
    (listedInMishna true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FlayedAnimalAndTheGallbladder

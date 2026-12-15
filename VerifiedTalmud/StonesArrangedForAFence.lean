import VerifiedTalmud.Catalog
/-! 69a:1–3. Stones arranged for a fence; Rabbi Ḥiyya’s “piled” is emended to “arranged”. Under the Rabbis arrangement decides; the third flag marks Rabbi Meir’s view. Rabbi Meir includes stones made ready even if not arranged; the Rabbis only arranged ones. ר"מ is Rabbi Meir. -/
namespace Talmud.StonesArrangedForAFence
open Catalog

def paragraph1 : List String := ["גמ׳", "מאי", "אבנים", "שהן", "לצרכה", "הכא", "תרגימו", "אבני", "דאכפא", "עולא", "אמר", "אבנים", "הסדורות", "לגדר", "והא", "תני", "ר'", "חייא", "אבנים", "צבורות", "לגדר", "תני", "סדורות"]
def paragraph2 : List String := ["הכא", "תרגימו", "אבני", "דאכפא", "לר\"מ", "דמתקנן", "אע\"ג", "דלא", "מחתן", "לרבנן", "הוא", "דמחתן"]
def paragraph3 : List String := ["ולעולא", "דאמר", "אבנים", "הסדורות", "לגדר", "לר\"מ", "דמתקנן", "אע\"ג", "דלא", "סדרן", "לרבנן", "הוא", "דסדרן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev included (ready arranged meirView : Bool) : Bool := if meirView then ready else arranged

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 9).take 2 = ["עולא", "אמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 15).take 3 = ["תני", "ר'", "חייא"]) else
  if p = «rabbi-meir» then decide ((words.drop 27).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 5 = ["אבנים", "צבורות", "לגדר", "תני", "סדורות"]) ∧
    (included r true false = true ∧ included r false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 45).take 3 = ["לרבנן", "הוא", "דסדרן:"]) ∧
    (included true a true = true ∧ included false a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StonesArrangedForAFence

import VerifiedTalmud.Catalog
/-! 90a:3–4. Model the two thighs for either listed animal category. The aligned explanation takes agreement with Yehuda to concern Noahide scope and disagreement to concern bilateral application. -/
namespace Talmud.YehudaAndTheTwoThighsObjection
open Catalog

def paragraph3 : List String := ["מאן", "שמעת", "ליה", "האי", "סברא", "ר'", "יהודה", "והא", "מתניתין", "דלא", "כרבי", "יהודה", "דקתני", "נוהג", "בבהמה", "ובחיה", "בירך", "של", "ימין", "ובירך", "של", "שמאל"]
def paragraph4 : List String := ["האי", "תנא", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph3 ++ paragraph4
abbrev compared := «rabbi-yehudah-b-ilai»
abbrev covers (both right : Bool) := both || right
abbrev position (bilateral : Bool) := (true, bilateral)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 9 = ["נוהג", "בבהמה", "ובחיה", "בירך", "של", "ימין", "ובירך", "של", "שמאל"]) ∧
    (covers true r = covers true (!r) ∧ covers true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 9 = ["האי", "תנא", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (compared = «rabbi-yehudah-b-ilai» ∧ (position true).1 = (position false).1 ∧ (position true).2 ≠ (position false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaAndTheTwoThighsObjection

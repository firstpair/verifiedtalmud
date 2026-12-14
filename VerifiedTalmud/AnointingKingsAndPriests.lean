import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:4–5. Code the crown shape as one and the shape of the letter that Rav Menashya bar Gadda identifies as a Greek kaf as two. Code placing oil between the eyelashes as one and pouring on the head as two. The act held to be preferable is done first; this ordering is the assumption of the model. -/
namespace Talmud.AnointingKingsAndPriests
open Catalog

def paragraph4 : List String := ["ת\"ר", "כיצד", "מושחין", "את", "המלכים", "כמין", "נזר", "ואת", "הכהנים", "כמין", "כי", "מאי", "כמין", "כי", "אמר", "רב", "מנשיא", "בר", "גדא", "כמין", "כף", "יוני"]
def paragraph5 : List String := ["תני", "חדא", "בתחלה", "מוצקין", "שמן", "על", "ראשו", "ואח\"כ", "נותנין", "לו", "שמן", "בין", "ריסי", "עיניו", "ותניא", "אחריתי", "בתחלה", "נותנין", "לו", "שמן", "בין", "ריסי", "עיניו", "ואח\"כ", "מוצקים", "לו", "שמן", "על", "ראשו", "תנאי", "היא", "איכא", "דאמרי", "משיחה", "עדיפא", "ואיכא", "דאמרי", "יציקה", "עדיפא"]

def words : List String := paragraph4 ++ paragraph5
abbrev shape (king : Bool) : Nat := if king then 1 else 2
abbrev firstAct (anointingPreferred : Bool) : Nat := if anointingPreferred then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-menashya-b-gada» then decide ((words.drop 15).take 4 = ["רב", "מנשיא", "בר", "גדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 1).take 10 = ["כיצד", "מושחין", "את", "המלכים", "כמין", "נזר", "ואת", "הכהנים", "כמין", "כי"]) ∧
    (shape true = 1 ∧ shape false = 2 ∧ shape true ≠ shape false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-menashya-b-gada» = true ∧
     (words.drop 53).take 8 = ["איכא", "דאמרי", "משיחה", "עדיפא", "ואיכא", "דאמרי", "יציקה", "עדיפא"]) ∧
    (firstAct true = 1 ∧ firstAct false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnointingKingsAndPriests

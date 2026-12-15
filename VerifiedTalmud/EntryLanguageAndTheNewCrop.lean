import VerifiedTalmud.Catalog
/-! 37a:1–2. Test the exceptions mentioned in the opening clause. Hold other reasons for application abroad outside the model. Both tefillin and firstborn donkey redemption have entry language yet apply abroad. Compare the two predicted flags to the observed pair. -/
namespace Talmud.EntryLanguageAndTheNewCrop
open Catalog

def paragraph1 : List String := ["חוץ", "מן", "הערלה", "וכלאים", "ר\"א", "אומר", "אף", "החדש"]
def paragraph2 : List String := ["גמ׳", "מאי", "תלויה", "ומאי", "שאינה", "תלויה", "אילימא", "תלויה", "דכתיב", "בה", "ביאה", "ושאינה", "תלויה", "דלא", "כתיב", "בה", "ביאה", "והרי", "תפילין", "ופטר", "חמור", "דכתיב", "בהן", "ביאה", "ונוהגין", "בין", "בארץ", "בין", "בח\"ל"]

def words : List String := paragraph1 ++ paragraph2
abbrev abroad (eliezer orla mixed newGrain : Bool) := orla || mixed || (eliezer && newGrain)
abbrev entryTest (entry : Bool) := !entry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["ר\"א"]) else
  false

theorem textualCase (o m n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 8 = ["חוץ", "מן", "הערלה", "וכלאים", "ר\"א", "אומר", "אף", "החדש"]) ∧
    (abroad true o m n ≠ abroad false o m n ↔ o = false ∧ m = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 12 = ["והרי", "תפילין", "ופטר", "חמור", "דכתיב", "בהן", "ביאה", "ונוהגין", "בין", "בארץ", "בין", "בח\"ל"]) ∧
    ((entryTest true, entryTest true) ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EntryLanguageAndTheNewCrop

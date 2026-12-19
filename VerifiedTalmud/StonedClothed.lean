import VerifiedTalmud.Catalog
/-! 45a:1. Rabbi Yehuda. The flag says whether a woman. -/
namespace Talmud.StonedClothed
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "האיש", "מכסין", "אותו", "פרק", "אחד", "מלפניו", "ואשה", "שני", "פרקים", "בין", "מלפניה", "בין", "מלאחריה", "מפני", "שכולה", "ערוה", "דברי", "ר'", "יהודה", "וחכמים", "אומרים", "האיש", "נסקל", "ערום", "ואין", "האשה", "נסקלת", "ערומה"]

abbrev naked4531 (woman : Bool) : Bool := !woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 3 = ["דברי", "ר'", "יהודה"]) ∧
    (naked4531 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 7 = ["האיש", "נסקל", "ערום", "ואין", "האשה", "נסקלת", "ערומה"]) ∧
    (naked4531 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonedClothed

import VerifiedTalmud.Catalog
/-! 49b:7–8. The flag records eating. The dish is the one brought before Rabbi Yehuda and Rabbi Shimon. The numbers only order the effect on the face: he says that with salt it would be all the stronger. -/
namespace Talmud.BeetsWithoutSalt
open Catalog

def paragraph7 : List String := ["רבי", "יהודה", "ורבי", "שמעון", "אייתו", "לקמייהו", "בלוספיין", "רבי", "יהודה", "אכל", "ר'", "שמעון", "לא", "אכל", "א\"ל", "רבי", "יהודה", "מאי", "טעמא", "לא", "אכיל", "מר", "אמר", "ליה", "ר'", "שמעון", "אלו", "אין", "יוצאין", "מבני", "מעים", "כל", "עיקר", "אמר", "ליה", "רבי", "יהודה", "כ\"ש", "שנסמוך", "עליהן", "למחר"]
def paragraph8 : List String := ["רבי", "יהודה", "הוה", "יתיב", "קמיה", "דר'", "טרפון", "אמר", "ליה", "רבי", "טרפון", "היום", "פניך", "צהובין", "אמר", "ליה", "אמש", "יצאו", "עבדיך", "לשדה", "והביאו", "לנו", "תרדין", "ואכלנום", "בלא", "מלח", "ואם", "אכלנום", "במלח", "כל", "שכן", "שהיו", "פנינו", "צהובין"]

def words : List String := paragraph7 ++ paragraph8
abbrev eater (ate : Bool) : Person := if ate then «rabbi-yehudah-b-ilai» else «shimon-bar-yochai»
abbrev glow (salt : Bool) : Nat := if salt then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["רבי", "יהודה", "אכל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["שמעון", "לא", "אכל"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 50).take 3 = ["רבי", "טרפון", "היום"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 7).take 3 = ["רבי", "יהודה", "אכל"]) ∧
    (eater true = «rabbi-yehudah-b-ilai» ∧ eater false = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 64).take 3 = ["ואכלנום", "בלא", "מלח"]) ∧
    (glow false < glow true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeetsWithoutSalt

import VerifiedTalmud.Catalog
/-! 85b:2–3. The flags mark lifting and placing. As on Shabbat, he is liable only after both lifting and placing. The flags mark carriers in front, who passed the courtyard wall, and carriers behind. Only the front ones render their garments impure though nothing was placed, so one carrier group in two is defiled. -/
namespace Talmud.AmiCarryingUntilPlaced
open Catalog

def paragraph2 : List String := ["א\"ר", "אמי", "המוציא", "בשר", "פסח", "מחבורה", "לחבורה", "אינו", "חייב", "עד", "שיניח", "הוצאה", "כתיב", "ביה", "כשבת", "מה", "שבת", "עד", "דעבד", "עקירה", "והנחה", "אף", "ה\"נ", "עד", "דעבד", "עקירה", "והנחה"]
def paragraph3 : List String := ["מתיב", "רבי", "אבא", "בר", "ממל", "היו", "סובלים", "אותן", "במוטות", "הראשונים", "יצאו", "חוץ", "לחומת", "העזרה", "והאחרונים", "לא", "יצאו", "הראשונים", "מטמאין", "בגדים", "והאחרונים", "אין", "מטמאין", "בגדים", "והא", "לא", "נח"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (lifted placed : Bool) : Bool := lifted && placed
abbrev defiled (front rear : Bool) : Nat := (if front then 1 else 0) + (if rear then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 2 = ["א\"ר", "אמי"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 27).take 5 = ["מתיב", "רבי", "אבא", "בר", "ממל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 7).take 4 = ["אינו", "חייב", "עד", "שיניח"]) ∧
    (liable true false = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 44).take 7 = ["הראשונים", "מטמאין", "בגדים", "והאחרונים", "אין", "מטמאין", "בגדים"]) ∧
    (defiled true false = 1 ∧ defiled true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmiCarryingUntilPlaced

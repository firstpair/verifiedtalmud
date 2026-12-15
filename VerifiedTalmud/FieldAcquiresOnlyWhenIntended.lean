import VerifiedTalmud.Catalog
/-! 118a:7–8. The first flag marks a giver who intends to transfer, the second that the object lies in the owner’s field; the owner’s knowledge is not an input. A courtyard acquires for its owner even without his knowledge. Here the wall owner only evades his duty and does not intend to transfer, so the field does not acquire although the stones lie in it. -/
namespace Talmud.FieldAcquiresOnlyWhenIntended
open Catalog

def paragraph7 : List String := ["אמאי", "ותקנה", "ליה", "שדהו", "דאמר", "ר'", "יוסי", "בר'", "חנינא", "חצירו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]
def paragraph8 : List String := ["ה\"מ", "היכא", "דקא", "מיכוין", "לאקנויי", "ליה", "אבל", "הכא", "אישתמוטי", "הוא", "דקא", "מישתמיט", "ליה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev yardAcquires (giverIntends inHisField : Bool) : Bool := giverIntends && inHisField

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 9).take 7 = ["חצירו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]) ∧
    (yardAcquires true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 22).take 6 = ["אבל", "הכא", "אישתמוטי", "הוא", "דקא", "מישתמיט"]) ∧
    (yardAcquires false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FieldAcquiresOnlyWhenIntended

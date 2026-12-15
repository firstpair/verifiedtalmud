import VerifiedTalmud.Catalog
/-! 13b:4–5. Rabbi Yosei: an animal offering’s blood, meat and fats are one body, but the frankincense is not part of the meal offering; the flags mark one body and intent about the other part. Rabbi Yosei, the Tanna of the mishna, taken as Rabbi Yosei ben Ḥalafta; anyone the model marks as so answering is he. -/
namespace Talmud.RabbiYoseiOnFrankincenseAndPiggul
open Catalog

def paragraph4 : List String := ["מאי", "וכן", "אתה", "אומר", "מהו", "דתימא", "טעמא", "דרבי", "יוסי", "בלבונה", "משום", "דלאו", "מינה", "דמנחה", "היא", "אבל", "בשני", "בזיכי", "לבונה", "דמינה", "דהדדי", "נינהו", "אימא", "מפגלי", "אהדדי", "קמ\"ל"]
def paragraph5 : List String := ["ומי", "מצית", "אמרת", "טעמא", "דר'", "יוסי", "בלבונה", "לאו", "משום", "דלאו", "מינה", "דמנחה", "היא", "והא", "קתני", "סיפא", "אמרו", "לו", "מה", "שינתה", "מן", "הזבח", "אמר", "להן", "הזבח", "דמו", "ובשרו", "ואימוריו", "אחד", "ולבונה", "אינה", "מן", "המנחה"]

def words : List String := paragraph4 ++ paragraph5
abbrev renderedPiggul (oneBody intentOnOther : Bool) : Bool := oneBody && intentOnOther
abbrev answered (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["דרבי", "יוסי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 55).take 4 = ["ולבונה", "אינה", "מן", "המנחה"]) ∧
    (renderedPiggul true true = true ∧ renderedPiggul false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 2 = ["דרבי", "יוסי"]) ∧
    (∀ p : Person, answered p = true → p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiYoseiOnFrankincenseAndPiggul

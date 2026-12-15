import VerifiedTalmud.Catalog
/-! 125b:3–4. The first flag marks impurity pressed between two chests, the second an opening of a handbreadth between them. With no such opening it is all contact. By touch, by carrying and by a tent: three. Carrying is counted as the base one. Rabbi Yosei is the tanna Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.PressedImpurityAndRabbiYoseiTouch
open Catalog

def paragraph3 : List String := ["אמר", "רבי", "זירא", "בטומאה", "רצוצה", "בין", "ב'", "מגדלים", "עסקינן", "ואין", "ביניהן", "פותח", "טפח", "דכולה", "נגיעה", "היא"]
def paragraph4 : List String := ["ומאן", "תנא", "דקרי", "לאהל", "נוגע", "ר'", "יוסי", "היא", "דתניא", "ר'", "יוסי", "אומר", "מלא", "תרווד", "רקב", "מטמא", "במגע", "ובמשא", "ובאהל"]

def words : List String := paragraph3 ++ paragraph4
abbrev allContact (pressed openingHandbreadth : Bool) : Bool := pressed && !openingHandbreadth
abbrev modes (touches tent : Bool) : Nat := 1 + (if touches then 1 else 0) + (if tent then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "זירא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 3 = ["ר'", "יוסי", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 8 = ["בין", "ב'", "מגדלים", "עסקינן", "ואין", "ביניהן", "פותח", "טפח"]) ∧
    (allContact true false = true ∧ allContact p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 31).take 4 = ["מטמא", "במגע", "ובמשא", "ובאהל"]) ∧
    (modes true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PressedImpurityAndRabbiYoseiTouch

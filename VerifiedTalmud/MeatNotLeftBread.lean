import VerifiedTalmud.Catalog
/-! 9a:3–5. No check. The flag says whether bread; leaves. -/
namespace Talmud.MeatNotLeftBread
open Catalog

def paragraph3 : List String := ["ואמאי", "נימא", "אכלתיה", "מי", "לא", "תנן", "מדורו'", "העכו\"ם", "טמאים", "וכמה", "ישהה", "במדור", "ויהא", "המדור", "צריך", "בדיקה", "ארבעים", "יום"]
def paragraph4 : List String := ["ואע\"פ", "שאין", "לו", "אשה", "וכל", "מקום", "שחולדה", "וחזיר", "יכולין", "להלוך", "א\"צ", "בדיקה"]
def paragraph5 : List String := ["א\"ר", "זירא", "לא", "קשיא", "הא", "בבשר", "והא", "בלחם", "בבשר", "לא", "משיירא", "בלחם", "משיירא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev leaves5054 (bread : Bool) : Bool := bread

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 22).take 8 = ["וכל", "מקום", "שחולדה", "וחזיר", "יכולין", "להלוך", "א\"צ", "בדיקה"]) ∧
    (leaves5054 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 38).take 5 = ["בבשר", "לא", "משיירא", "בלחם", "משיירא"]) ∧
    (leaves5054 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatNotLeftBread

import VerifiedTalmud.Catalog
/-! 113a:4–5. The first flag marks a being that may avenge itself now, a snake or a gentile, the second one that will grow up. Rav warns against provoking a snake or a gentile. The baraita adds that one should not provoke a small gentile, a small snake or a young scholar, since they will grow into their power. -/
namespace Talmud.RavsAdviceToHiyya
open Catalog

def paragraph4 : List String := ["א\"ל", "רב", "לחייא", "בריה", "לא", "תשתי", "סמא", "ולא", "תשוור", "ניגרא", "ולא", "תעקר", "ככא", "ולא", "תקנא", "בחיויא", "ולא", "תקנא", "בארמאה"]
def paragraph5 : List String := ["תנו", "רבנן", "ג'", "אין", "מתקנאין", "בהן", "ואלו", "הן", "נכרי", "קטן", "ונחש", "קטן", "ותלמיד", "קטן", "מ\"ט", "דמלכותייהו", "אחורי", "אודנייהו", "קאי"]

def words : List String := paragraph4 ++ paragraph5
abbrev warned (dangerous small : Bool) : Bool := dangerous || small

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 2).take 1 = ["לחייא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 13).take 6 = ["ולא", "תקנא", "בחיויא", "ולא", "תקנא", "בארמאה"]) ∧
    (warned true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 21).take 12 = ["ג'", "אין", "מתקנאין", "בהן", "ואלו", "הן", "נכרי", "קטן", "ונחש", "קטן", "ותלמיד", "קטן"]) ∧
    (warned d true = true ∧ warned false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavsAdviceToHiyya

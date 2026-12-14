import VerifiedTalmud.Catalog
/-! 112a:11–12. The five products are flour, fine flour, bran, coarse bran and the residue, one se’a each. The Amorite says they once took one hundred and twenty kor; the native answers that sixty kor was from one side only. -/
namespace Talmud.FiveSeahFromASeahInJudea
open Catalog

def paragraph11 : List String := ["תניא", "אמר", "רבי", "יוסי", "סאה", "ביהודה", "היתה", "עושה", "חמש", "סאין", "סאה", "קמח", "סאה", "סלת", "סאה", "סובין", "סאה", "מורסין", "וסאה", "קיבוריא", "א\"ל", "ההוא", "צדוקי", "לר'", "חנינא", "יאה", "משבחיתו", "בה", "בארעכון", "בית", "סאה", "אחת", "הניח", "לי", "אבא", "ממנה", "משח", "ממנה", "חמר", "ממנה", "עיבור", "ממנה", "קיטניות", "ממנה", "רועות", "מקנתי"]
def paragraph12 : List String := ["א\"ל", "ההוא", "בר", "אמוראה", "לבר", "ארעא", "דישראל", "האי", "[תאלתא]", "דקיימא", "אגודא", "דירדנא", "כמה", "גדריתו", "מינה", "אמר", "ליה", "שיתין", "כורי", "א\"ל", "אכתי", "לא", "עייליתו", "בה", "אחריבתוה", "אנן", "מאה", "ועשרים", "כורי", "הוה", "גזרינן", "מינה", "אמר", "ליה", "אנא", "נמי", "מחד", "גיסא", "קאמינא", "לך"]

def words : List String := paragraph11 ++ paragraph12
abbrev yieldSeah (flour fine bran coarse rest : Nat) : Nat := flour + fine + bran + coarse + rest
abbrev palmYield (sides perSide : Nat) : Nat := sides * perSide

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 3 = ["אמר", "רבי", "יוסי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 23).take 2 = ["לר'", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 6 = ["סאה", "ביהודה", "היתה", "עושה", "חמש", "סאין"]) ∧
    (yieldSeah 1 1 1 1 1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 72).take 3 = ["מאה", "ועשרים", "כורי"]) ∧
    (palmYield 2 60 = 120 ∧ palmYield 1 60 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveSeahFromASeahInJudea

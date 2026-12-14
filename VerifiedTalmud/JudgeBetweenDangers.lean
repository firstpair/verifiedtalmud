import VerifiedTalmud.Catalog
/-! 109b:8. Count the sword and Gehenna once each. Divide the sixty warriors of the verse into two groups in any way. The division is hypothetical. -/
namespace Talmud.JudgeBetweenDangers
open Catalog

def words : List String := ["דאמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "לעולם", "יראה", "דיין", "עצמו", "כאילו", "חרב", "מונחת", "לו", "בין", "יריכותיו", "וגיהנם", "פתוחה", "לו", "מתחתיו", "שנאמר", "(שיר", "השירים", "ג,", "ז)", "הנה", "מטתו", "שלשלמה", "ששים", "גבורים", "סביב", "לה", "מגבורי", "ישראל", "וגו'", "מפחד", "בלילות", "מפחד", "של", "גיהנם", "שדומה", "ללילה:"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 1 = ["יונתן"]) else
  if p = «king-solomon» then decide ((words.drop 29).take 1 = ["שלשלמה"]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 13).take 9 = ["חרב", "מונחת", "לו", "בין", "יריכותיו", "וגיהנם", "פתוחה", "לו", "מתחתיו"]) ∧
    (s = 1 → g = 1 → s + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n a b : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 30).take 4 = ["ששים", "גבורים", "סביב", "לה"]) ∧
    (n = 60 → a + b = n → 30 ≤ a ∨ 30 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.JudgeBetweenDangers

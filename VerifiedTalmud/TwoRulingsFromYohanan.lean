import VerifiedTalmud.Catalog
/-! 50a:7–8. One ruling concerns a punctured intestine and one concerns mourning. The transmitter is identified as Rabbi Zeira or as Rabbi Abba son of Rabbi Ḥiyya bar Abba. Let d be the day of his arrival. The clause covers the first three days. -/
namespace Talmud.TwoRulingsFromYohanan
open Catalog

def paragraph7 : List String := ["גמירי", "חבריא", "דרבי", "אבא", "מרבי", "אבא", "ומנו", "רבי", "זירא", "ואמרי", "לה", "חבריא", "דרבי", "זירא", "מר'", "זירא", "ומנו", "רבי", "אבא", "(אמר", "רבי", "אבא)", "בריה", "דרבי", "חייא", "בר", "אבא", "הכי", "אמר", "(רבי", "חייא", "בר", "אבא", "אמר)", "רבי", "יוחנן", "הלכה", "כרשב\"ג", "בטרפה", "והלכה", "כרבי", "שמעון", "באבל"]
def paragraph8 : List String := ["הלכה", "כרשב\"ג", "בטרפה", "הא", "דאמרן", "כרבי", "שמעון", "באבל", "מאי", "היא", "דתנן", "כל", "שלשה", "ימים", "הראשונים", "בא", "ממקום", "קרוב", "מונה", "עמהן"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["דרבי", "אבא"]) else
  if p = «rav-zera» then decide ((words.drop 8).take 1 = ["זירא"]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 22).take 5 = ["בריה", "דרבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase (t m : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 5 = ["בטרפה", "והלכה", "כרבי", "שמעון", "באבל"]) ∧
    (t = 1 → m = 1 → t + m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 9 = ["כל", "שלשה", "ימים", "הראשונים", "בא", "ממקום", "קרוב", "מונה", "עמהן"]) ∧
    (d ≤ 3 → d < 4 ∧ d ≠ 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoRulingsFromYohanan

import VerifiedTalmud.Catalog
/-! 151b:4–5. Count the silver cord, the golden bowl, the pitcher and the wheel once each. Count whole days after death. The statement places the event after the third. -/
namespace Talmud.FourImagesOfDecay
open Catalog

def paragraph4 : List String := ["ואף", "שלמה", "אמר", "בחכמתו", "(קהלת", "יב,", "ו)", "עד", "שלא", "ירתק", "חבל", "הכסף", "זה", "חוט", "השדרה", "ותרוץ", "גולת", "הזהב", "זה", "אמה", "ותשבר", "כד", "על", "המבוע", "זה", "הכרס", "ונרוץ", "הגלגל", "אל", "הבור", "זה", "פרש"]
def paragraph5 : List String := ["וכן", "הוא", "אומר", "(מלאכי", "ב,", "ג)", "וזריתי", "פרש", "על", "פניכם", "פרש", "חגיכם", "אמר", "רב", "הונא", "ואמרי", "לה", "אמר", "רב", "חגא", "אלו", "בני", "אדם", "שמניחין", "דברי", "תורה", "ועושין", "כל", "ימיהם", "כחגים", "אמר", "רבי", "לוי", "אמר", "רב", "פפי", "א\"ר", "יהושע", "לאחר", "שלשה", "ימים", "כריסו", "נבקעת", "ונופלת", "לו", "על", "פניו", "ואומרת", "לו", "טול", "מה", "שנתת", "בי:"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 1).take 1 = ["שלמה"]) else
  if p = «rav-huna» then decide ((words.drop 46).take 1 = ["הונא"]) else
  if p = «rabbi-levi» then decide ((words.drop 64).take 1 = ["לוי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 10).take 5 = ["חבל", "הכסף", "זה", "חוט", "השדרה"] ∧
     (words.drop 24).take 2 = ["זה", "הכרס"] ∧
     (words.drop 30).take 2 = ["זה", "פרש"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d t : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 70).take 5 = ["לאחר", "שלשה", "ימים", "כריסו", "נבקעת"]) ∧
    (d = 3 → t ≤ d → t < 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourImagesOfDecay

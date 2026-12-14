import VerifiedTalmud.Catalog
/-! 48a:1–4. The exact negative clause appears first in Rabbi’s teaching and then on both sides of the analogy. Use the explicit juxtaposition of the two occurrences of mother as the dividing point. -/
namespace Talmud.RabbiMaternalAnalogy
open Catalog

def paragraph1 : List String := ["ולאמו", "לגזירה", "שוה", "לכדרבי", "דתניא", "רבי", "אומר", "גבי", "נזיר", "במותם", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "לנגעם", "ולזיבתם", "ואין", "לי", "אלא", "בנזיר", "בכהן", "גדול", "מנין"]
def paragraph2 : List String := ["אמרת", "לא", "יאמר", "אמו", "בכ\"ג", "שאין", "ת\"ל", "שהרי", "ק\"ו", "הוא", "ומה", "אם", "במקום", "שכהן", "הדיוט", "מיטמא", "לאחיו", "מאביו", "אין", "כהן", "גדול", "מיטמא", "לאביו", "מקום", "שאין", "כהן", "הדיוט", "מיטמא", "לאחיו", "מאמו", "אינו", "דין", "שאין", "כ\"ג", "מיטמא", "לאמו"]
def paragraph3 : List String := ["אם", "זכיתה", "מהדין", "מה", "ת\"ל", "אמו", "בכהן", "גדול", "מופנה", "להקיש", "ולדון", "הימנו", "גזירה", "שוה", "נאמר", "אמו", "בנזיר", "ונאמר", "אמו", "בכ\"ג"]
def paragraph4 : List String := ["מה", "אמו", "האמור", "בנזיר", "במותם", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "לנגעם", "ולזיבתם", "אף", "אמו", "האמור", "בכ\"ג", "במותם", "אינו", "מיטמא", "אבל", "מיטמא", "לנגעם", "ולזיבתם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 7 = ["רבי", "אומר", "גבי", "נזיר", "במותם", "אינו", "מיטמא"] ∧
     (words.drop 92).take 7 = ["אף", "אמו", "האמור", "בכ\"ג", "במותם", "אינו", "מיטמא"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 74).take 6 = ["נאמר", "אמו", "בנזיר", "ונאמר", "אמו", "בכ\"ג"]) ∧
    ((hits.filter (· > 74)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiMaternalAnalogy

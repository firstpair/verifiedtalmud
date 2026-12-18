import VerifiedTalmud.Catalog
/-! 13a:1–3. At Chullin 12b:6–7 Hiyya bar Abba reports Yohanan’s question and Ami objects. The reply distinguishes thought alone from visible conduct. Treat either proposed reason as sufficient for moving north. Assume only the two explanations under discussion. The text leaves lack of room in the south possible. -/
namespace Talmud.AChangeOfPlaceAsEvidenceOfIntent
open Catalog

def paragraph1 : List String := ["ואין", "להן", "מחשבה"]
def paragraph2 : List String := ["אמר", "ליה", "מחשבה", "גרידתא", "לא", "קא", "מיבעיא", "ליה", "כי", "קא", "מיבעיא", "ליה", "מחשבתו", "ניכרת", "מתוך", "מעשיו"]
def paragraph3 : List String := ["כגון", "דהוה", "קיימא", "עולה", "בדרום", "ואתיוה", "בצפון", "ושחטה", "מאי", "מדאתייא", "בצפון", "ושחט", "איכוין", "לה", "או", "דילמא", "מקום", "הוא", "דלא", "איתרמי", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context12bp6 : List String := ["א\"ר", "חייא", "בר", "אבא", "בעי", "רבי", "יוחנן", "קטן", "יש", "לו", "מחשבה", "או", "אין", "לו", "מחשבה"]
def context12bp7 : List String := ["א\"ל", "רבי", "אמי", "ותיבעי", "ליה", "מעשה", "מ\"ש", "מעשה", "דלא", "קא", "מבעיא", "ליה", "דתנן", "יש", "להן", "מעשה", "מחשבה", "נמי", "לא", "תיבעי", "ליה", "דתנן", "אין", "להן", "מחשבה"]
abbrev move1930 (intent noRoom : Bool) := intent || noRoom
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((context12bp6.drop 1).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context12bp6.drop 5).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-ammi» then decide ((context12bp7.drop 1).take 2 = ["רבי", "אמי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 3 = ["ואין", "להן", "מחשבה"] ∧
     (words.drop 15).take 4 = ["מחשבתו", "ניכרת", "מתוך", "מעשיו"]) ∧
    (move1930 true n = move1930 false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 28).take 5 = ["מדאתייא", "בצפון", "ושחט", "איכוין", "לה"] ∧
     (words.drop 33).take 7 = ["או", "דילמא", "מקום", "הוא", "דלא", "איתרמי", "ליה"]) ∧
    ((∀ i, move1930 i n = true → i = true) ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AChangeOfPlaceAsEvidenceOfIntent

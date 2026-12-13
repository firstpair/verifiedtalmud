import VerifiedTalmud.Catalog
/-! 20b:1–3. Within the first paragraph the two repetitions surround the request for forgiveness. The later statement of forgiveness is separate. Their request follows both repetitions. The conditional forgiveness precedes the named teaching on flexibility. -/
namespace Talmud.EleazarCraftsmanAppeal
open Catalog

def paragraph1 : List String := ["נזדמן", "לו", "אדם", "אחד", "שהיה", "מכוער", "ביותר", "אמר", "לו", "שלום", "עליך", "רבי", "ולא", "החזיר", "לו", "אמר", "לו", "ריקה", "כמה", "מכוער", "אותו", "האיש", "שמא", "כל", "בני", "עירך", "מכוערין", "כמותך", "אמר", "לו", "איני", "יודע", "אלא", "לך", "ואמור", "לאומן", "שעשאני", "כמה", "מכוער", "כלי", "זה", "שעשית", "כיון", "שידע", "בעצמו", "שחטא", "ירד", "מן", "החמור", "ונשתטח", "לפניו", "ואמר", "לו", "נעניתי", "לך", "מחול", "לי", "אמר", "לו", "איני", "מוחל", "לך", "עד", "שתלך", "לאומן", "שעשאני", "ואמור", "לו", "כמה", "מכוער", "כלי", "זה", "שעשית"]
def paragraph2 : List String := ["היה", "מטייל", "אחריו", "עד", "שהגיע", "לעירו", "יצאו", "בני", "עירו", "לקראתו", "והיו", "אומרים", "לו", "שלום", "עליך", "רבי", "רבי", "מורי", "מורי", "אמר", "להם", "למי", "אתם", "קורין", "רבי", "רבי", "אמרו", "לו", "לזה", "שמטייל", "אחריך", "אמר", "להם", "אם", "זה", "רבי", "אל", "ירבו", "כמותו", "בישראל", "אמרו", "לו", "מפני", "מה", "אמר", "להם", "כך", "וכך", "עשה", "לי", "אמרו", "לו", "אעפ\"כ", "מחול", "לו", "שאדם", "גדול", "בתורה", "הוא"]
def paragraph3 : List String := ["אמר", "להם", "בשבילכם", "הריני", "מוחל", "לו", "ובלבד", "שלא", "יהא", "רגיל", "לעשות", "כן", "מיד", "נכנס", "רבי", "אלעזר", "בן", "רבי", "שמעון", "ודרש", "לעולם", "יהא", "אדם", "רך", "כקנה", "ואל", "יהא", "קשה", "כארז", "ולפיכך", "זכה", "קנה", "ליטול", "הימנה", "קולמוס", "לכתוב", "בו", "ספר", "תורה", "תפילין", "ומזוזות:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
set_option maxRecDepth 4096
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 37).take 5).map letters
def hits := (List.range paragraph1.length).filter fun i => i+formula.length ≤ paragraph1.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 147).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 33).take 4 = ["לך", "ואמור", "לאומן", "שעשאני"] ∧
     (words.drop 62).take 4 = ["עד", "שתלך", "לאומן", "שעשאני"] ∧
     (words.drop 55).take 2 = ["מחול", "לי"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 55 ∧ 55 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 126).take 2 = ["מחול", "לו"] ∧
     (words.drop 134).take 4 = ["בשבילכם", "הריני", "מוחל", "לו"] ∧
     (words.drop 146).take 5 = ["רבי", "אלעזר", "בן", "רבי", "שמעון"]) ∧
    (hits.getLast?.getD 0 < 126 ∧ 126 < 134 ∧ 134 < 146) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EleazarCraftsmanAppeal

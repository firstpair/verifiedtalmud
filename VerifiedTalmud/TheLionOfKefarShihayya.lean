import VerifiedTalmud.Catalog
/-! 122b:5. He asked: My son, how do you know this testimony? The Gemara cites this as inquiry, against the claim that he did not require it. The first flag marks the question, the second the witness’s detailed answer. He drove off the troop with a fig branch and was called the lion, but after a while he fell ill and died. Identified with the catalog’s Yoḥanan ben Yonatan, the lion from Kefar Shiḥla (the Jerusalem Talmud spelling of the same village). -/
namespace Talmud.TheLionOfKefarShihayya
open Catalog

def words : List String := ["ורבי", "טרפון", "לא", "בעי", "דרישה", "וחקירה", "והתניא", "מעשה", "באדם", "אחד", "שבא", "לפני", "רבי", "טרפון", "להעיד", "עדות", "אשה", "אמר", "לו", "בני", "היאך", "אתה", "יודע", "עדות", "זו", "אמר", "לו", "אני", "והוא", "היינו", "הולכין", "בדרך", "ורדף", "אחרינו", "גייס", "ונתלה", "בייחור", "תאנה", "ופשחו", "והחזיר", "את", "הגייס", "לאחוריו", "אמרתי", "לו", "יישר", "כחך", "אריה", "אמר", "לי", "יפה", "כוונת", "לשמי", "שכך", "קורין", "אותי", "בעירי", "יוחנן", "בן", "יונתן", "אריה", "דמכפר", "שיחיא", "לימים", "חלה", "ומת"]

abbrev inquired (askedHow gaveDetails : Bool) : Bool := askedHow
abbrev livesAfter (escaped laterIll : Bool) : Bool := escaped && !laterIll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 11).take 3 = ["לפני", "רבי", "טרפון"]) else
  if p = «johanan-b-jonathan-the-lion-from-kefar-shihla» then decide ((words.drop 57).take 3 = ["יוחנן", "בן", "יונתן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «johanan-b-jonathan-the-lion-from-kefar-shihla» = true ∧
     (words.drop 19).take 6 = ["בני", "היאך", "אתה", "יודע", "עדות", "זו"]) ∧
    (inquired true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «johanan-b-jonathan-the-lion-from-kefar-shihla» = true ∧
     (words.drop 63).take 3 = ["לימים", "חלה", "ומת"]) ∧
    (livesAfter true true = false ∧ livesAfter true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLionOfKefarShihayya

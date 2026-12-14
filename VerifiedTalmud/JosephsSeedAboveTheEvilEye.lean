import VerifiedTalmud.Catalog
/-! 36b:5–7. Joshua tells them to hide from the evil eye. The first flag marks Joseph’s seed, the second hiding; the evil eye has no power over Joseph’s seed in any case. Rabbi Abbahu reads “by a fountain” as “above the eye”; Rabbi Yosei son of Rabbi Ḥanina derives it from “let them grow like fish”, whom the water covers. -/
namespace Talmud.JosephsSeedAboveTheEvilEye
open Catalog

def paragraph5 : List String := ["אדרבה", "מפני", "שלוי", "למטה", "בצרי", "להו", "הכי", "קאמר", "אף", "על", "פי", "שלוי", "למטה", "בני", "יוסף", "עמהם", "שנאמר", "(יהושע", "יז,", "יד)", "וידברו", "בני", "יוסף", "את", "יהושע", "לאמר", "מדוע", "נתתה", "לי", "נחלה", "גורל", "אחד", "וחבל", "אחד", "ואני", "עם", "רב", "ויאמר", "אליהם", "יהושע", "אם", "עם", "רב", "אתה", "עלה", "לך", "היערה"]
def paragraph6 : List String := ["אמר", "להן", "לכו", "והחבאו", "עצמכם", "ביערים", "שלא", "תשלוט", "בכם", "עין", "הרע", "אמרו", "ליה", "זרעיה", "דיוסף", "לא", "שלטא", "ביה", "עינא", "בישא", "דכתיב", "(בראשית", "מט,", "כב)", "בן", "פורת", "יוסף", "בן", "פורת", "עלי", "עין", "ואמר", "ר'", "אבהו", "אל", "תהי", "קורא", "עלי", "עין", "אלא", "עולי", "עין"]
def paragraph7 : List String := ["רבי", "יוסי", "בר'", "חנינא", "אמר", "מהכא", "(בראשית", "מח,", "טז)", "וידגו", "לרוב", "בקרב", "הארץ", "מה", "דגים", "שבים", "מים", "מכסין", "עליהן", "ואין", "העין", "שולטת", "בהן", "אף", "זרעו", "של", "יוסף", "אין", "העין", "שולטת", "בהן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev eyeRules (josephsSeed hidden : Bool) := !josephsSeed && !hidden
def sourceOf (fishVerse : Bool) : Person := if fishVerse then «rabbi-yose-b-chanina» else «rabbi-abahu»

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 13).take 3 = ["בני", "יוסף", "עמהם"]) else
  if p = «joshua» then decide ((words.drop 37).take 3 = ["ויאמר", "אליהם", "יהושע"]) else
  if p = «rabbi-abahu» then decide ((words.drop 78).take 3 = ["ואמר", "ר'", "אבהו"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 89).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 60).take 7 = ["זרעיה", "דיוסף", "לא", "שלטא", "ביה", "עינא", "בישא"]) ∧
    (eyeRules true h = false ∧ eyeRules false true = false ∧ eyeRules false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «joseph» = true ∧
     inPassage «joshua» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 112).take 8 = ["אף", "זרעו", "של", "יוסף", "אין", "העין", "שולטת", "בהן"]) ∧
    (sourceOf false = «rabbi-abahu» ∧ sourceOf true = «rabbi-yose-b-chanina») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JosephsSeedAboveTheEvilEye

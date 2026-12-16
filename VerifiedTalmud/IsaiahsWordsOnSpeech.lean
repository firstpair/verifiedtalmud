import VerifiedTalmud.Catalog
/-! 33a:8. The opening identifies vulgar speech as the offense. The quoted clause repeats the mouth imagery and uses the related singular noun. The exposition describes orphans and widows together as crying out without receiving an answer. -/
namespace Talmud.IsaiahsWordsOnSpeech
open Catalog

def words : List String := ["בעון", "נבלות", "פה", "צרות", "רבות", "וגזירות", "קשות", "מתחדשות", "ובחורי", "שונאי", "ישראל", "מתים", "יתומים", "ואלמנות", "צועקין", "ואינן", "נענין", "שנא'", "(ישעיהו", "ט,", "טז)", "על", "כן", "על", "בחוריו", "לא", "ישמח", "ה'", "ואת", "יתומיו", "[ואת]", "(ו)", "אלמנותיו", "לא", "ירחם", "כי", "כלו", "חנף", "ומרע", "וכל", "פה", "דובר", "נבלה", "בכל", "זאת", "לא", "שב", "אפו", "ועוד", "ידו", "נטויה"]

abbrev frame240 := words.take 3
abbrev speech240 := (words.drop 39).take 4
abbrev plea240 := (words.drop 12).take 5

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 18).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 3 = ["בעון", "נבלות", "פה"] ∧
     (words.drop 39).take 4 = ["וכל", "פה", "דובר", "נבלה"]) ∧
    (frame240 = ["בעון","נבלות","פה"] ∧ speech240 = ["וכל","פה","דובר","נבלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 12).take 5 = ["יתומים", "ואלמנות", "צועקין", "ואינן", "נענין"]) ∧
    (plea240 = ["יתומים","ואלמנות","צועקין","ואינן","נענין"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsaiahsWordsOnSpeech

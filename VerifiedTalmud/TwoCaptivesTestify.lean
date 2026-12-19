import VerifiedTalmud.Catalog
/-! 23b:1–5. The flag says whether mutual testimony. Believed. -/
namespace Talmud.TwoCaptivesTestify
open Catalog

def paragraph1 : List String := ["מתני׳", "שתי", "נשים", "שנשבו", "זאת", "אומרת", "נשביתי", "וטהורה", "אני", "וזאת", "אומרת", "נשביתי", "וטהורה", "אני", "אינן", "נאמנות", "ובזמן", "שהן", "מעידות", "זו", "את", "זו", "הרי", "אלו", "נאמנות:"]
def paragraph2 : List String := ["גמ׳", "ת\"ר", "אני", "טמאה", "וחברתי", "טהורה", "נאמנת", "אני", "טהורה", "וחברתי", "טמאה", "אינה", "נאמנת", "אני", "וחברתי", "טמאה", "נאמנת", "על", "עצמה", "ואינה", "נאמנת", "על", "חברתה", "אני", "וחברתי", "טהורה", "נאמנת", "על", "חברתה", "ואינה", "נאמנת", "על", "עצמה"]
def paragraph3 : List String := ["אמר", "מר", "אני", "טהורה", "וחברתי", "טמאה", "אינה", "נאמנת", "היכי", "דמי", "אי", "דליכא", "עדים", "על", "עצמה", "אמאי", "לא", "מהימנא", "נשביתי", "וטהורה", "אני", "קאמרה", "אלא", "פשיטא", "דאיכא", "עדים"]
def paragraph4 : List String := ["אימא", "מציעתא", "אני", "וחברתי", "טמאה", "נאמנת", "על", "עצמה", "ואינה", "נאמנת", "על", "חברתה", "ואי", "דאיכא", "עדים", "אמאי", "לא", "מהימנא", "אלא", "פשיטא", "דליכא", "עדים"]
def paragraph5 : List String := ["אימא", "סיפא", "אני", "וחברתי", "טהורה", "נאמנת", "על", "חברתה", "ואינה", "נאמנת", "על", "עצמה", "ואי", "דליכא", "עדים", "אעצמה", "אמאי", "לא", "מהימנא", "אלא", "פשיטא", "דאיכא", "עדים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev believed5484 (eachOther : Bool) : Bool := eachOther

theorem textualCase  :
    ((words.drop 14).take 2 = ["אינן", "נאמנות"]) ∧
    (believed5484 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["ובזמן", "שהן", "מעידות", "זו", "את", "זו", "הרי", "אלו", "נאמנות:"]) ∧
    (believed5484 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCaptivesTestify

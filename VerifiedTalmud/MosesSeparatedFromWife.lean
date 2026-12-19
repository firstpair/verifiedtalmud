import VerifiedTalmud.Catalog
/-! 87a:4. He reasoned. Return to your tents. -/
namespace Talmud.MosesSeparatedFromWife
open Catalog

def words : List String := ["ופירש", "מן", "האשה", "מאי", "דריש", "נשא", "קל", "וחומר", "בעצמו", "אמר", "ומה", "ישראל", "שלא", "דברה", "שכינה", "עמהן", "אלא", "שעה", "אחת", "וקבע", "להן", "זמן", "אמרה", "תורה", "(שמות", "יט,", "יא)", "והיו", "נכונים", "וגו'", "אל", "תגשו", "אני", "שכל", "שעה", "ושעה", "שכינה", "מדברת", "עמי", "ואינו", "קובע", "לי", "זמן", "על", "אחת", "כמה", "וכמה", "ומנלן", "דהסכים", "הקב\"ה", "על", "ידו", "דכתיב", "(דברים", "ה,", "כו)", "לך", "אמור", "להם", "שובו", "לכם", "לאהליכם", "וכתיב", "בתריה", "ואתה", "פה", "עמוד", "עמדי", "ואית", "דאמרי", "(במדבר", "יב,", "ח)", "פה", "אל", "פה", "אדבר", "בו"]

abbrev agreed4227 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ופירש", "מן", "האשה", "מאי", "דריש"]) ∧
    (agreed4227 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 56).take 6 = ["לך", "אמור", "להם", "שובו", "לכם", "לאהליכם"]) ∧
    (agreed4227 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesSeparatedFromWife

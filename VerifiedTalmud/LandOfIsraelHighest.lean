import VerifiedTalmud.Catalog
/-! 69b:1. The flag says whether it is the Land of Israel. “Who brought up … from the north.” -/
namespace Talmud.LandOfIsraelHighest
open Catalog

def words : List String := ["(דברים", "יז,", "ח)", "דברי", "ריבות", "בשעריך", "וקמת", "ועלית", "אלא", "ארץ", "ישראל", "גבוה", "מכל", "ארצות", "מנלן", "דכתיב", "(ירמיהו", "כג,", "ז)", "לכן", "הנה", "ימים", "באים", "נאם", "ה'", "לא", "יאמר", "עוד", "חי", "ה'", "אשר", "העלה", "את", "בני", "ישראל", "מארץ", "מצרים", "כי", "אם", "חי", "ה'", "אשר", "העלה", "ואשר", "הביא", "את", "בני", "ישראל", "מארץ", "צפון", "ומכל", "הארצות", "אשר", "הדחתים", "שם"]

abbrev higher3171 (israel : Bool) : Bool := israel

theorem textualCase  :
    ((words.drop 8).take 7 = ["אלא", "ארץ", "ישראל", "גבוה", "מכל", "ארצות", "מנלן"]) ∧
    (higher3171 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 9 = ["אשר", "העלה", "ואשר", "הביא", "את", "בני", "ישראל", "מארץ", "צפון"]) ∧
    (higher3171 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandOfIsraelHighest

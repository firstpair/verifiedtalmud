import VerifiedTalmud.Catalog
/-! 87b:2. Exempt. To father. -/
namespace Talmud.InjuresHisDaughter
open Catalog

def words : List String := ["איתיביה", "החובל", "בבנו", "גדול", "יתן", "לו", "מיד", "בבנו", "קטן", "יעשה", "לו", "סגולה", "החובל", "בבתו", "קטנה", "פטור", "ולא", "עוד", "אלא", "אחרים", "שחבלו", "בה", "חייבין", "ליתן", "לאביה", "ה\"נ", "בשבת:"]

abbrev exempt5306 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 4 = ["החובל", "בבתו", "קטנה", "פטור"]) ∧
    (exempt5306 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["אחרים", "שחבלו", "בה", "חייבין", "ליתן", "לאביה"]) ∧
    (exempt5306 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InjuresHisDaughter

import VerifiedTalmud.Catalog
/-! 92a:2. Eat from load. Not by hand. -/
namespace Talmud.DonkeyEatsFromLoad
open Catalog

def words : List String := ["ובחמור", "כשהיא", "פורקת:", "כשהיא", "פורקת", "מהיכן", "אכלה", "אימא", "עד", "שתהא", "פורקת", "תנינא", "להא", "דתנו", "רבנן", "חמור", "וגמל", "אוכלים", "ממשאוי", "שעל", "גביהן", "ובלבד", "שלא", "יטול", "בידו", "ויאכילם"]

abbrev eats4822 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 6 = ["חמור", "וגמל", "אוכלים", "ממשאוי", "שעל", "גביהן"]) ∧
    (eats4822 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["ובלבד", "שלא", "יטול", "בידו", "ויאכילם"]) ∧
    (eats4822 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyEatsFromLoad

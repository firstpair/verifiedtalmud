import VerifiedTalmud.Catalog
/-! 58b:7. Only of a Canaanite slave, about whom “with you” is not written. The flags mark a Hebrew slave and a wife. A Hebrew slave must be fed, since “with you” is written of him, and all the more so a wife. -/
namespace Talmud.HebrewSlaveWithYouAndHisWife
open Catalog

def words : List String := ["אי", "בשאינה", "ניזונת", "מאי", "למימרא", "אפי'", "למאן", "דאמר", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "הני", "מילי", "בעבד", "כנעני", "דלא", "כתיב", "ביה", "עמך", "אבל", "עבד", "עברי", "דכתיב", "ביה", "(דברים", "טו,", "יג)", "עמך", "לא", "וכל", "שכן", "אשתו"]

abbrev mustSustain (hebrewSlave wife : Bool) : Bool := hebrewSlave || wife

theorem textualCase  :
    ((words.drop 16).take 8 = ["הני", "מילי", "בעבד", "כנעני", "דלא", "כתיב", "ביה", "עמך"]) ∧
    (mustSustain false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 3 = ["וכל", "שכן", "אשתו"]) ∧
    (mustSustain true false = true ∧ mustSustain false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HebrewSlaveWithYouAndHisWife

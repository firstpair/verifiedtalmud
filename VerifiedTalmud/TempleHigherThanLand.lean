import VerifiedTalmud.Catalog
/-! 69a:15–16. Higher. Higher than all. -/
namespace Talmud.TempleHigherThanLand
open Catalog

def paragraph15 : List String := ["גמ׳", "עשרה", "יוחסים", "עלו", "מבבל", "מאי", "איריא", "דתני", "עלו", "מבבל", "ניתני", "הלכו", "לארץ", "ישראל", "מילתא", "אגב", "אורחיה", "קמ\"ל", "כדתניא", "(דברים", "יז,", "ח)", "וקמת", "ועלית", "אל", "המקום", "אשר", "יבחר", "ה'", "אלהיך", "מלמד", "שבית", "המקדש", "גבוה", "מכל", "ארץ", "ישראל", "וארץ", "ישראל", "גבוה", "מכל", "הארצות"]
def paragraph16 : List String := ["בשלמא", "בית", "המקדש", "גבוה", "מכל", "ארץ", "ישראל", "היינו", "דכתיב"]

def words : List String := paragraph15 ++ paragraph16
abbrev higher4858 : Bool := true

theorem textualCase  :
    ((words.drop 30).take 7 = ["מלמד", "שבית", "המקדש", "גבוה", "מכל", "ארץ", "ישראל"]) ∧
    (higher4858 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 5 = ["וארץ", "ישראל", "גבוה", "מכל", "הארצות"]) ∧
    (higher4858 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleHigherThanLand

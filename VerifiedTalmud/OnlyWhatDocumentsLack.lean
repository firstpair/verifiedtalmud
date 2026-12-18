import VerifiedTalmud.Catalog
/-! 9b:6–7. The flag says whether it applies to typical documents. Only what documents lack. -/
namespace Talmud.OnlyWhatDocumentsLack
open Catalog

def paragraph6 : List String := ["ותו", "ליכא", "והאיכא", "האומר", "תנו", "גט", "זה", "לאשתי", "ושטר", "שחרור", "זה", "לעבדי", "ומת", "לא", "יתנו", "לאחר", "מיתה", "תנו", "מנה", "לפלוני", "ומת", "יתנו", "לאחר", "מיתה"]
def paragraph7 : List String := ["כי", "קתני", "מילתא", "דליתיה", "בשטרות", "מילתא", "דאיתיה", "בשטרות", "לא", "קתני"]

def words : List String := paragraph6 ++ paragraph7
abbrev listed3337 (typicalDocuments : Bool) : Bool := !typicalDocuments

theorem textualCase  :
    ((words.drop 17).take 7 = ["תנו", "מנה", "לפלוני", "ומת", "יתנו", "לאחר", "מיתה"]) ∧
    (listed3337 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["כי", "קתני", "מילתא", "דליתיה", "בשטרות"]) ∧
    (listed3337 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyWhatDocumentsLack

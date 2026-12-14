import VerifiedTalmud.Catalog
/-! 19a:16–19. The list is copied from the paragraph. Each is explained as a description rather than a name; counting them would give nine. -/
namespace Talmud.SevenNamesOfGehenna
open Catalog

def paragraph16 : List String := ["א\"ר", "יהושע", "בן", "לוי", "ז'", "שמות", "יש", "לגיהנם", "ואלו", "הן", "שאול", "ואבדון", "ובאר", "שחת", "ובור", "שאון", "וטיט", "היון", "וצלמות", "וארץ", "התחתית"]
def paragraph17 : List String := ["שאול", "דכתיב", "(יונה", "ב,", "ג)", "מבטן", "שאול", "שועתי", "שמעת", "קולי", "אבדון", "דכתיב", "(תהלים", "פח,", "יב)", "היסופר", "בקבר", "חסדך", "אמונתך", "באבדון", "באר", "שחת", "דכתיב", "(תהלים", "טז,", "י)", "כי", "לא", "תעזוב", "נפשי", "לשאול", "לא", "תתן", "חסידך", "לראות", "שחת", "ובור", "שאון", "וטיט", "היון", "דכתיב", "(תהלים", "מ,", "ג)", "ויעלני", "מבור", "שאון", "מטיט", "היון", "וצלמות", "דכתיב", "(תהלים", "קז,", "י)", "יושבי", "חשך", "וצלמות", "וארץ", "התחתית", "גמרא", "הוא"]
def paragraph18 : List String := ["ותו", "ליכא", "והאיכא", "גיהנם", "גיא", "שעמוקה", "(בגיהנם)", "שהכל", "יורד", "לה", "על", "עסקי", "(הנם)"]
def paragraph19 : List String := ["והאיכא", "תפתה", "דכתיב", "(ישעיהו", "ל,", "לג)", "כי", "ערוך", "מאתמול", "תפתה", "ההוא", "שכל", "המתפתה", "ביצרו", "יפול", "שם"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def gehennaNames : List String := ["שאול", "אבדון", "באר שחת", "בור שאון", "טיט היון", "צלמות", "ארץ התחתית"]
def countNames (withDescriptions : Bool) : Nat := gehennaNames.length + (if withDescriptions then 2 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 5 = ["שמות", "יש", "לגיהנם", "ואלו", "הן"]) ∧
    (gehennaNames.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 105).take 6 = ["ההוא", "שכל", "המתפתה", "ביצרו", "יפול", "שם"]) ∧
    (countNames false = 7 ∧ countNames true = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenNamesOfGehenna

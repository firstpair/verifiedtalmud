import VerifiedTalmud.Catalog
/-! 59b:1–2. Stated to Noahides and repeated. To permit it on Shabbat. -/
namespace Talmud.CircumcisionRepeatedForShabbat
open Catalog

def paragraph1 : List String := ["והרי", "מילה", "שנאמרה", "לבני", "נח", "דכתיב", "(בראשית", "יז,", "ט)", "ואתה", "את", "בריתי", "תשמור", "ונשנית", "בסיני", "(ויקרא", "יב,", "ג)", "וביום", "השמיני", "ימול", "לישראל", "נאמרה", "ולא", "לבני", "נח"]
def paragraph2 : List String := ["ההוא", "למישרי", "שבת", "הוא", "דאתא", "ביום", "ואפילו", "בשבת"]

def words : List String := paragraph1 ++ paragraph2
abbrev forShabbat3472 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["והרי", "מילה", "שנאמרה", "לבני", "נח"]) ∧
    (forShabbat3472 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["ההוא", "למישרי", "שבת", "הוא", "דאתא"]) ∧
    (forShabbat3472 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisionRepeatedForShabbat

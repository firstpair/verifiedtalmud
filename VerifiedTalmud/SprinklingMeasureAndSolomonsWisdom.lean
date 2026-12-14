import VerifiedTalmud.Catalog
/-! 9a:18–19. The first flag says the water is in the vessel into which the hyssop is dipped, the second selects the view that sprinkling itself needs no measure. On that view only the water in the vessel must have a measure. The flags record that the water was sprinkled on the person and that he carried it. Sprinkling purifies the impure, while carrying the water makes the pure impure. -/
namespace Talmud.SprinklingMeasureAndSolomonsWisdom
open Catalog

def paragraph18 : List String := ["אפילו", "למ\"ד", "אינה", "צריכה", "שיעור", "ה\"מ", "אגבא", "דגברא", "אבל", "במנא", "בעינא", "שיעור", "כדתנן", "כמה", "יהיו", "במים", "ויהא", "בהן", "כדי", "הזאה", "כדי", "שיטבול", "ראשי", "גבעולין", "ויזה"]
def paragraph19 : List String := ["והיינו", "דאמר", "שלמה", "(קהלת", "ז,", "כג)", "אמרתי", "אחכמה", "והיא", "רחוקה", "ממני"]

def words : List String := paragraph18 ++ paragraph19
abbrev needsMeasure (inVessel noMeasureView : Bool) := inVessel || !noMeasureView
abbrev pureAfter (sprinkledOn carried : Bool) := sprinkledOn && !carried

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 25).take 3 = ["והיינו", "דאמר", "שלמה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 20).take 5 = ["כדי", "שיטבול", "ראשי", "גבעולין", "ויזה"]) ∧
    (needsMeasure i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s c : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 31).take 5 = ["אמרתי", "אחכמה", "והיא", "רחוקה", "ממני"]) ∧
    (pureAfter s c = true ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.SprinklingMeasureAndSolomonsWisdom

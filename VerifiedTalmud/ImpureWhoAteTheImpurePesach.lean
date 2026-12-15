import VerifiedTalmud.Catalog
/-! 95b:12–13. The first flag marks an offering eaten only by the pure, the second an impure eater. A lamb offered in impurity is not restricted to the pure, so they are exempt. Only for an offering that is eaten by the pure alone; then liability follows from his impurity. -/
namespace Talmud.ImpureWhoAteTheImpurePesach
open Catalog

def paragraph12 : List String := ["גמ׳", "ת\"ר", "זבין", "וזבות", "נדות", "ויולדות", "שאכלו", "בפסח", "שבא", "בטומאה", "יכול", "יהו", "חייבין", "תלמוד", "לומר", "(ויקרא", "ז,", "יט)", "כל", "טהור", "יאכל", "בשר", "(ויקרא", "ז,", "כ)", "והנפש", "אשר", "תאכל", "בשר", "מזבח", "השלמים", "אשר", "לה'", "וטומאתו", "עליו", "ונכרתה"]
def paragraph13 : List String := ["נאכל", "לטהורים", "חייבים", "עליו", "משום", "טמא", "ושאינו", "נאכל", "לטהורין", "אין", "טמאין", "חייבין", "עליו", "משום", "טמא"]

def words : List String := paragraph12 ++ paragraph13
abbrev liable (eatenOnlyByPure impureEater : Bool) : Bool := eatenOnlyByPure && impureEater

theorem textualCase  :
    ((words.drop 2).take 8 = ["זבין", "וזבות", "נדות", "ויולדות", "שאכלו", "בפסח", "שבא", "בטומאה"]) ∧
    (liable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 36).take 6 = ["נאכל", "לטהורים", "חייבים", "עליו", "משום", "טמא"]) ∧
    (liable true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImpureWhoAteTheImpurePesach

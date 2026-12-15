import VerifiedTalmud.Catalog
/-! 14b:14–15. The number is the board’s width in handbreadths. A board four handbreadths wide disqualifies; three is below that measure. The numbers are the width and the part outside the sukka. Laid over the doorway, three handbreadths are inside and one outside, so the inner part is three. -/
namespace Talmud.BoardOverTheSukkaEntrance
open Catalog

def paragraph14 : List String := ["לימא", "מסייע", "ליה", "אינה", "מחזקת", "כדי", "ראשו", "ורובו", "ושולחנו", "או", "שנפרצה", "בה", "פרצה", "כדי", "שיזדקר", "בה", "גדי", "בבת", "ראש", "או", "שנתן", "עליה", "נסר", "שהוא", "רחב", "ארבעה", "טפחים", "אע\"פ", "שלא", "הכניס", "לתוכה", "אלא", "שלשה", "טפחים", "פסולה"]
def paragraph15 : List String := ["היכי", "דמי", "(מאי)", "לאו", "כגון", "שהפכן", "על", "צידיהם", "לא", "הכא", "במאי", "עסקינן", "כגון", "דאנחה", "אפומא", "דמטללתא", "דעייל", "תלתא", "לגיו", "ואפיק", "חד", "לבר", "דהוה", "ליה", "פסל", "היוצא", "מן", "הסוכה", "וכל", "פסל", "היוצא", "מן", "הסוכה", "נידון", "כסוכה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev disqualifyingBoard (width : Nat) : Bool := decide (width ≥ 4)
abbrev insideWidth (width outside : Nat) : Nat := width - outside

theorem textualCase  :
    ((words.drop 22).take 5 = ["נסר", "שהוא", "רחב", "ארבעה", "טפחים"]) ∧
    (disqualifyingBoard 4 = true ∧ disqualifyingBoard 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Nat) :
    ((words.drop 51).take 6 = ["דעייל", "תלתא", "לגיו", "ואפיק", "חד", "לבר"]) ∧
    (w ≥ 4 → insideWidth w (w - 3) = 3) := by
  refine ⟨by decide, ?_⟩
  unfold insideWidth
  omega

end Talmud.BoardOverTheSukkaEntrance

import VerifiedTalmud.Catalog
/-! 27a:8–9. The first flag says the fluid flows through breaking, the second that blood of life is spilled there. Rav Yeimar reads vezavaḥta as “from where it flows, break it”, and the neck meets both conditions. Mucus flows from the nose by itself, not through breaking, so the nose fails the first condition. Both conditions are needed. -/
namespace Talmud.NeckBecauseBloodFlowsByBreaking
open Catalog

def paragraph8 : List String := ["רב", "יימר", "אמר", "אמר", "קרא", "(דברים", "יב,", "כא)", "וזבחת", "ממקום", "שזב", "חתהו", "מאי", "משמע", "דהאי", "חתהו", "לישנא", "דמתבר", "הוא", "דכתיב", "(דברים", "א,", "כא)", "אל", "תירא", "ואל", "תחת"]
def paragraph9 : List String := ["ואימא", "מחוטמו", "זב", "על", "ידי", "חתוי", "בעינן", "והאי", "זב", "מאליו", "הוא", "ואימא", "מלבו", "ותו", "שהייה", "דרסה", "חלדה", "הגרמה", "ועיקור", "מנלן", "אלא", "גמרא", "שחיטה", "מן", "הצואר", "נמי", "גמרא"]

def words : List String := paragraph8 ++ paragraph9
abbrev slaughterPlace (flowsByBreaking bloodOfLife : Bool) : Bool := flowsByBreaking && bloodOfLife

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 0).take 2 = ["רב", "יימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yeimar» = true ∧
     (words.drop 8).take 4 = ["וזבחת", "ממקום", "שזב", "חתהו"]) ∧
    (slaughterPlace true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yeimar» = true ∧
     (words.drop 29).take 9 = ["זב", "על", "ידי", "חתוי", "בעינן", "והאי", "זב", "מאליו", "הוא"]) ∧
    (slaughterPlace a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NeckBecauseBloodFlowsByBreaking

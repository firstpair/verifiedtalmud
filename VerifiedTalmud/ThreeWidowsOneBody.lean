import VerifiedTalmud.Catalog
/-! 77b:2–4. The flags mark distinct women and warnings, the number the acts. Without warnings he is liable only once. Distinct names do not suffice; distinct bodies are required, and here there is one woman. -/
namespace Talmud.ThreeWidowsOneBody
open Catalog

def paragraph2 : List String := ["אלא", "שבא", "על", "אלמנה", "אחת", "שלש", "ביאות", "היכי", "דמי", "אי", "דלא", "אתרו", "ביה", "פשיטא", "דאינו", "חייב", "אלא", "אחת"]
def paragraph3 : List String := ["אלא", "דאתרו", "ביה", "אכל", "חדא", "וחדא", "אמאי", "אינו", "חייב", "אלא", "אחת", "והתנן", "נזיר", "שהיה", "שותה", "יין", "כל", "היום", "כולו", "אינו", "חייב", "אלא", "אחת", "אמרו", "לו", "אל", "תשתה", "אל", "תשתה", "והוא", "שותה", "חייב", "על", "כל", "אחת", "ואחת"]
def paragraph4 : List String := ["לא", "צריכא", "שבא", "על", "אלמנת", "ראובן", "שהיתה", "אלמנת", "שמעון", "שהיתה", "אלמנת", "לוי", "מהו", "דתימא", "הרי", "שמות", "מוחלקים", "קמ\"ל", "גופים", "מוחלקים", "בעינן", "וליכא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev counts (distinctBodies warned : Bool) (acts : Nat) : Nat := if distinctBodies && warned then acts else 1

theorem textualCase  :
    ((words.drop 25).take 4 = ["אינו", "חייב", "אלא", "אחת"]) ∧
    (counts false false 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 72).take 4 = ["גופים", "מוחלקים", "בעינן", "וליכא"]) ∧
    (counts false w 3 = 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeWidowsOneBody

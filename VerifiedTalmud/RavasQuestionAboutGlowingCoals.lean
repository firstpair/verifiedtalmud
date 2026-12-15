import VerifiedTalmud.Catalog
/-! 75b:3–4. On the proposed joint reading, dim coals lack fire and a bare flame lacks coals. The aligned edition expands the abbreviation as Rabbi Yehuda HaNasi. Use a single Boolean for counting glowing coals as fire. This isolates the difficulty before any subsequent solution. -/
namespace Talmud.RavasQuestionAboutGlowingCoals
open Catalog

def paragraph3 : List String := ["רבא", "רמי", "מי", "אמר", "ר'", "גחלים", "איקרו", "אש", "ורמינהי", "גחלי", "יכול", "עוממות", "ת\"ל", "אש", "אי", "אש", "יכול", "שלהבת", "ת\"ל", "גחלי", "הא", "כיצד", "מביא", "מן", "הלוחשות", "(אלמא", "גחלים", "לא", "איקרי", "אש"]
def paragraph4 : List String := ["אמרי)", "והא", "גופא", "קשיא", "אמרת", "גחלי", "יכול", "עוממות", "אלמא", "לוחשות", "אש", "נינהו", "אימא", "סיפא", "אי", "אש", "יכול", "שלהבת", "ת\"ל", "גחלי", "אלמא", "אפילו", "לוחשות", "לאו", "אש", "נינהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev both (coal fire : Bool) := coal && fire

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabi» then decide ((words.drop 4).take 1 = ["ר'"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["רבא", "רמי", "מי", "אמר", "ר'", "גחלים", "איקרו", "אש"] ∧
     (words.drop 9).take 11 = ["גחלי", "יכול", "עוממות", "ת\"ל", "אש", "אי", "אש", "יכול", "שלהבת", "ת\"ל", "גחלי"]) ∧
    (both true false = false ∧ both false true = false ∧ both true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 4 = ["אלמא", "לוחשות", "אש", "נינהו"] ∧
     (words.drop 50).take 6 = ["אלמא", "אפילו", "לוחשות", "לאו", "אש", "נינהו"]) ∧
    (¬ (f = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavasQuestionAboutGlowingCoals

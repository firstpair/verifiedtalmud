import VerifiedTalmud.Catalog
/-! 39a:8–9. The names are compared as written. The first flag marks its resemblance to a forbidden creature. The second marks that scales were seen. -/
namespace Talmud.FishMnemonics
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אשי", "שפר", "נונא", "שרי", "קדש", "נונא", "אסיר", "וסימניך", "(שמות", "טז,", "כג)", "קדש", "לה'", "איכא", "דאמרי", "קבר", "נונא", "אסור", "וסימניך", "קברי", "עובדי", "כוכבים"]
def paragraph9 : List String := ["רבי", "עקיבא", "איקלע", "לגינזק", "אייתו", "לקמיה", "ההוא", "נונא", "דהוה", "דמי", "לחיפושא", "חפייה", "בדיקולא", "חזא", "ביה", "קלפי", "ושרייה", "רב", "אשי", "איקלע", "לטמדוריא", "אייתו", "לקמיה", "ההוא", "נונא", "דהוה", "דמי", "לצלופחא", "נקטיה", "להדי", "יומא", "חזא", "דהוה", "ביה", "צימחי", "ושרייה"]

def words : List String := paragraph8 ++ paragraph9
abbrev allowed (fish : String) := fish == "שפר"
abbrev permits (looksForbidden scales : Bool) := scales

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 24).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 6 = ["שפר", "נונא", "שרי", "קדש", "נונא", "אסיר"]) ∧
    (allowed "שפר" = true ∧ allowed "קדש" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 4 = ["חזא", "ביה", "קלפי", "ושרייה"]) ∧
    (permits l s = s) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.FishMnemonics

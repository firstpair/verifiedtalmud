import VerifiedTalmud.Catalog
/-! 10a:15. The earlier exchange identifies Antoninus and Rabbi Yehuda HaNasi. The reported gesture is one radish per visit. Its repetition, as interpreted in the narrative, contrasts a sequence with a single collective action. The continuation distinguishes speaking openly, whispering and a nonverbal sign. Test the last as the only mode here without speech. -/
namespace Talmud.TheDailyGardenSign
open Catalog

def words : List String := ["א\"ל", "מצערין", "לי", "חשובי", "[רומאי]", "מעייל", "ליה", "לגינא", "כל", "יומא", "עקר", "ליה", "פוגלא", "ממשרא", "קמיה", "אמר", "ש\"מ", "הכי", "קאמר", "לי", "את", "קטול", "חד", "חד", "מינייהו", "ולא", "תתגרה", "בהו", "בכולהו"]
def context10ap14 : List String := ["א\"ל", "אנטונינוס", "לרבי", "בעינא", "דימלוך", "אסוירוס", "ברי", "תחותי", "ותתעביד", "טבריא", "קלניא", "ואי", "אימא", "להו", "חדא", "עבדי", "תרי", "לא", "עבדי", "אייתי", "גברא", "ארכביה", "אחבריה", "ויהב", "ליה", "יונה", "לעילאי", "בידיה", "וא\"ל", "לתתאה", "אימר", "לעילא", "דלמפרח", "מן", "ידיה", "יונה", "אמר", "שמע", "מינה", "הכי", "קאמר", "לי", "את", "בעי", "מינייהו", "דאסוירוס", "ברי", "ימלוך", "תחותי", "ואימא", "ליה", "לאסוירוס", "דתעביד", "טבריא", "קלניא"]
def context10bp1 : List String := ["ולימא", "ליה", "מימר", "[בהדיא]", "אמר", "שמעי", "(בי)", "חשובי", "רומי", "ומצערו", "ליה", "ולימא", "ליה", "בלחש", "משום", "דכתיב", "(קהלת", "י,", "כ)", "כי", "עוף", "השמים", "יוליך", "את", "הקול"]


def signs (days : Nat) := List.replicate days 1
def verbal (direct whisper : Bool) := direct || whisper

def inPassage (p : Person) : Bool :=
  if p = «antoninus1» then decide ((context10ap14.drop 0).take 2 = ["א\"ל", "אנטונינוס"]) else
  if p = «rabi» then decide ((context10ap14.drop 2).take 2 = ["לרבי", "בעינא"]) else
  false

theorem daily (n : Nat) :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 7 = ["כל", "יומא", "עקר", "ליה", "פוגלא", "ממשרא", "קמיה"] ∧
     (words.drop 22).take 3 = ["חד", "חד", "מינייהו"]) ∧
    ((signs n).length = n ∧ (signs n).sum = n) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => decide
  | succ n ih => simp [signs,List.replicate_succ] at * <;> omega

theorem communication :
    (inPassage «antoninus1» = true ∧
     inPassage «rabi» = true ∧
     (context10bp1.drop 11).take 3 = ["ולימא", "ליה", "בלחש"] ∧
     (words.drop 16).take 4 = ["ש\"מ", "הכי", "קאמר", "לי"]) ∧
    (verbal false false = false ∧ verbal true false = true ∧ verbal false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDailyGardenSign

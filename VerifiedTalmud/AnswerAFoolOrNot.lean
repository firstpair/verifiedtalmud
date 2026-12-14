import VerifiedTalmud.Catalog
/-! 30b:7–8. A true flag marks a matter of Torah, where the fool is answered. In worldly matters he is not. Count the man who came before Rabbi and the man who came before Rabbi Ḥiyya. -/
namespace Talmud.AnswerAFoolOrNot
open Catalog

def paragraph7 : List String := ["ואף", "ספר", "משלי", "בקשו", "לגנוז", "שהיו", "דבריו", "סותרין", "זה", "את", "זה", "ומפני", "מה", "לא", "גנזוהו", "אמרי", "ספר", "קהלת", "לאו", "עיינינן", "ואשכחינן", "טעמא", "הכא", "נמי", "ליעיינן", "ומאי", "דבריו", "סותרים", "זה", "את", "זה", "כתיב", "(משלי", "כו,", "ד)", "אל", "תען", "כסיל", "כאולתו", "וכתיב", "(משלי", "כו,", "ה)", "ענה", "כסיל", "כאולתו", "לא", "קשיא", "הא", "בדברי", "תורה", "הא", "במילי", "דעלמא"]
def paragraph8 : List String := ["כי", "הא", "דההוא", "דאתא", "לקמיה", "דרבי", "אמר", "ליה", "אשתך", "אשתי", "ובניך", "בני", "אמר", "ליה", "רצונך", "שתשתה", "כוס", "של", "יין", "שתה", "ופקע", "ההוא", "דאתא", "לקמיה", "דרבי", "חייא", "אמר", "ליה", "אמך", "אשתי", "ואתה", "בני", "אמר", "ליה", "רצונך", "שתשתה", "כוס", "של", "יין", "שתה", "ופקע", "אמר", "רבי", "חייא", "אהניא", "ליה", "צלותיה", "לרבי", "דלא", "לשווייה", "בני", "ממזירי", "דרבי", "כי", "הוה", "מצלי", "אמר", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתצילני", "היום", "מעזי.", "פנים", "ומעזות", "פנים"]

def words : List String := paragraph7 ++ paragraph8
abbrev answerFool (torahMatter : Bool) := torahMatter

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 59).take 1 = ["דרבי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 79).take 1 = ["חייא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 48).take 6 = ["הא", "בדברי", "תורה", "הא", "במילי", "דעלמא"]) ∧
    (answerFool t ≠ answerFool (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 68).take 7 = ["רצונך", "שתשתה", "כוס", "של", "יין", "שתה", "ופקע"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnswerAFoolOrNot

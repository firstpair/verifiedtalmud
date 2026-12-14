import VerifiedTalmud.Catalog
/-! 25a:7–9. Count great, mighty and awesome as the three fixed terms and the next three as additions. A thousand thousands of thousands is the cube of one thousand, built here in three steps. -/
namespace Talmud.ThreePraisesAndMore
open Catalog

def paragraph7 : List String := ["ההוא", "דנחית", "קמיה", "דרבי", "חנינא", "אמר", "האל", "הגדול", "הגבור", "והנורא", "האדיר", "והחזק", "והאמיץ"]
def paragraph8 : List String := ["אמר", "ליה", "סיימתינהו", "לשבחיה", "דמרך", "השתא", "הני", "תלתא", "אי", "לאו", "דכתבינהו", "משה", "באורייתא", "ואתו", "כנסת", "הגדולה", "ותקנינהו", "אנן", "לא", "אמרינן", "להו", "ואת", "אמרת", "כולי", "האי", "משל", "לאדם", "שהיו", "לו", "אלף", "אלפי", "אלפים", "דינרי", "זהב", "והיו", "מקלסין", "אותו", "(באלף)", "דינרי", "כסף", "לא", "גנאי", "הוא", "לו"]
def paragraph9 : List String := ["אמר", "רבי", "חנינא", "הכל", "בידי", "שמים", "חוץ", "מיראת", "שמים", "שנאמר", "(דברים", "י,", "יב)", "ועתה", "ישראל", "מה", "ה'", "אלהיך", "שואל", "מעמך", "כי", "אם", "ליראה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 4).take 1 = ["חנינא"]) else
  if p = «moses» then decide ((words.drop 24).take 1 = ["משה"]) else
  false

theorem textualCase (f t : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     (words.drop 6).take 7 = ["האל", "הגדול", "הגבור", "והנורא", "האדיר", "והחזק", "והאמיץ"]) ∧
    (f = 3 → t = 6 → t - f = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k m g : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «moses» = true ∧
     (words.drop 42).take 5 = ["אלף", "אלפי", "אלפים", "דינרי", "זהב"]) ∧
    (k = 1000 → m = 1000 * k → g = 1000 * m → g = 1000000000) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreePraisesAndMore

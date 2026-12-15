import VerifiedTalmud.Catalog
/-! 23b:11–13. On the reply’s reading the word is already needed for the specific courtyard prohibition if that prohibition is scriptural. The transfer argument requires that burning in the immediate case is already taught elsewhere. Model availability of the proposed inference. -/
namespace Talmud.CompetingUsesOfTheRestrictivePronoun
open Catalog

def paragraph11 : List String := ["אי", "סבר", "לה", "כר'", "יהודה", "תיפוק", "ליה", "מהיכא", "דנפקא", "ליה", "לר'", "יהודה", "(שמות", "כב,", "ל)", "מלכלב", "תשליכון", "אותו"]
def paragraph12 : List String := ["קסבר", "חולין", "שנשחטו", "בעזרה", "דאורייתא", "מנין", "דכתיב", "(ויקרא", "ו,", "כג)", "כל", "חטאת", "אשר", "יובא", "מדמה", "וגו'"]
def paragraph13 : List String := ["שאין", "ת\"ל", "באש", "תשרף", "ומה", "ת\"ל", "באש", "תשרף", "אם", "אינו", "ענין", "לגופו", "דכתיב", "(ויקרא", "י,", "טז)", "והנה", "שורף", "תנהו", "ענין", "לכל", "איסורין", "שבתורה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev freePronoun (courtyard : Bool) := !courtyard
abbrev route (courtyard alreadyTaught : Bool) := freePronoun courtyard || alreadyTaught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אי", "סבר", "לה", "כר'", "יהודה"] ∧
     (words.drop 15).take 3 = ["מלכלב", "תשליכון", "אותו"] ∧
     (words.drop 18).take 5 = ["קסבר", "חולין", "שנשחטו", "בעזרה", "דאורייתא"]) ∧
    (freePronoun c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 4 = ["שאין", "ת\"ל", "באש", "תשרף"] ∧
     (words.drop 42).take 4 = ["אם", "אינו", "ענין", "לגופו"] ∧
     (words.drop 52).take 5 = ["תנהו", "ענין", "לכל", "איסורין", "שבתורה"]) ∧
    (route true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CompetingUsesOfTheRestrictivePronoun

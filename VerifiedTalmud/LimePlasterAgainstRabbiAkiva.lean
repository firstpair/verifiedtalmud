import VerifiedTalmud.Catalog
/-! 6a:1–2. The egg membrane, though lower, is a secondary appended to se’et, so it is answerable; the lime of the Sanctuary is lower and not so appended, which remains difficult. One above the other: ranking snow 4, lime 3, wool 2, egg membrane 1, each secondary sits directly below its primary. -/
namespace Talmud.LimePlasterAgainstRabbiAkiva
open Catalog

def paragraph1 : List String := ["האי", "מאי", "בשלמא", "בלא", "סיד", "היכל", "קרום", "ביצה", "לא", "קשיא", "דאע\"ג", "דקרום", "ביצה", "מתתאי", "דשאת", "רחמנא", "אמר", "(ויקרא", "יד,", "נו)", "ולשאת", "ולספחת", "ספחת", "טפילה", "לשאת", "אע\"ג", "דמנחתא", "מיניה", "טובא", "אלא", "סיד", "היכל", "קשיא", "אלא", "מחוורתא", "מתניתין", "דלא", "כרבי", "עקיבא"]
def paragraph2 : List String := ["והיכא", "שמעינן", "לרבי", "עקיבא", "זו", "למעלה", "מזו"]

def words : List String := paragraph1 ++ paragraph2
abbrev answerable (appended lowerShade : Bool) := appended || !lowerShade
abbrev directlyBelow (upper lower : Nat) : Bool := lower + 1 == upper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 37).take 2 = ["כרבי", "עקיבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 10 = ["אלא", "סיד", "היכל", "קשיא", "אלא", "מחוורתא", "מתניתין", "דלא", "כרבי", "עקיבא"]) ∧
    (answerable true l = true ∧ answerable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 39).take 7 = ["והיכא", "שמעינן", "לרבי", "עקיבא", "זו", "למעלה", "מזו"]) ∧
    (directlyBelow 4 3 = true ∧ directlyBelow 2 1 = true ∧ directlyBelow 4 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimePlasterAgainstRabbiAkiva

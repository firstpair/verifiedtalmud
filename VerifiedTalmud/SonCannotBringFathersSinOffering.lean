import VerifiedTalmud.Catalog
/-! 27b:1–2. The flags mark an animal designated by the sinner himself and designated for this very sin. The mishna requires both: a son may not bring his father’s sin offering, and fat eaten yesterday does not transfer to fat eaten today. The flags mark an offering of his own and an offering his father designated. “His offering”: he fulfils his obligation with his own and not with his father’s. -/
namespace Talmud.SonCannotBringFathersSinOffering
open Catalog

def paragraph1 : List String := ["מתני׳", "המפריש", "חטאתו", "ומת", "לא", "יביאנו", "בנו", "תחתיו", "לא", "יביאנו", "מחטא", "אל", "חטא", "אפי'", "הפריש", "על", "חלב", "שאכל", "אמש", "לא", "יביאנה", "על", "חלב", "שאכל", "היום", "שנאמר", "(ויקרא", "ד,", "כג)", "קרבנו", "על", "חטאתו", "עד", "שיהא", "קרבנו", "לשם", "חטאתו:"]
def paragraph2 : List String := ["גמ׳", "מנא", "ה\"מ", "דת\"ר", "קרבנו", "בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו"]

def words : List String := paragraph1 ++ paragraph2
abbrev atones (designatedForHimself forThisSin : Bool) := designatedForHimself && forThisSin
abbrev fulfils (own fathers : Bool) := own && !fathers

theorem textualCase (s : Bool) :
    ((words.drop 4).take 4 = ["לא", "יביאנו", "בנו", "תחתיו"]) ∧
    (atones false s = false ∧ atones true false = false ∧ atones true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    ((words.drop 41).take 8 = ["קרבנו", "בקרבנו", "הוא", "יוצא", "ואינו", "יוצא", "בקרבן", "אביו"]) ∧
    (fulfils true false = true ∧ fulfils o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SonCannotBringFathersSinOffering

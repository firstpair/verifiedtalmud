import VerifiedTalmud.Catalog
/-! 70a:8–9. A true second flag marks a stated condition. The animal is a guilt offering if the man is a leper and a voluntary peace offering if he is not. -/
namespace Talmud.DoubtfulLeperConditionalOffering
open Catalog

def paragraph8 : List String := ["ואי", "כרבי", "שמעון", "דאמר", "חטאת", "קבעה", "אע\"ג", "דלא", "קרב", "אשם", "ניתי", "אחר", "דהא", "שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "לייתי", "ולתני"]
def paragraph9 : List String := ["דתניא", "אמר", "ר\"ש", "למחרת", "מביא", "אשמו", "ולוגו", "עמו", "ומעמידו", "בשער", "נקנור", "ומתנה", "עליו", "ואומר", "אם", "מצורע", "הוא", "הרי", "אשמו", "ולוגו", "עמו", "ואם", "לאו", "אשם", "זה", "יהא", "שלמי", "נדבה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayBring (doubt conditionStated : Bool) := !doubt || conditionStated
abbrev asGuilt (leper : Bool) := leper
abbrev asPeace (leper : Bool) := !leper

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["כרבי", "שמעון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 3 = ["דאמר", "לייתי", "ולתני"]) ∧
    (mayBring true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 14 = ["אם", "מצורע", "הוא", "הרי", "אשמו", "ולוגו", "עמו", "ואם", "לאו", "אשם", "זה", "יהא", "שלמי", "נדבה"]) ∧
    ((asGuilt l || asPeace l) = true ∧ (asGuilt l && asPeace l) = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DoubtfulLeperConditionalOffering

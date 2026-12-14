import VerifiedTalmud.Catalog
/-! 17a:10–11. The first flag marks actual impurity, which fits Rav. The second marks corrupted deeds. The answer counts corrupted deeds as if the offering were brought in impurity. -/
namespace Talmud.HaggaiImpureDeeds
open Catalog

def paragraph10 : List String := ["ת\"ש", "(חגי", "ב,", "יד)", "ויען", "חגי", "ויאמר", "כן", "העם", "הזה", "וכן", "הגוי", "הזה", "לפני", "נאם", "ה'", "וגו'", "בשלמא", "לרב", "היינו", "דכתיב", "טמא", "אלא", "לשמואל", "אמאי", "טמא"]
def paragraph11 : List String := ["איתמוהי", "קא", "מתמה", "והא", "וכן", "כל", "מעשה", "ידיהם", "כתיב", "אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי", "מתוך", "שקלקלו", "את", "מעשיהם", "מעלה", "עליהם", "הכתוב", "כאילו", "הקריבו", "בטומאה"]

def words : List String := paragraph10 ++ paragraph11
abbrev impure (literal spoiled : Bool) := literal || spoiled

def inPassage (p : Person) : Bool :=
  if p = «haggai» then decide ((words.drop 5).take 1 = ["חגי"]) else
  if p = «rav» then decide ((words.drop 18).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 23).take 1 = ["לשמואל"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «haggai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 9 = ["בשלמא", "לרב", "היינו", "דכתיב", "טמא", "אלא", "לשמואל", "אמאי", "טמא"]) ∧
    (impure l s = false ↔ l = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «haggai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 4 = ["מתוך", "שקלקלו", "את", "מעשיהם"] ∧
     (words.drop 48).take 3 = ["כאילו", "הקריבו", "בטומאה"]) ∧
    (impure false true = true ∧ impure l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HaggaiImpureDeeds

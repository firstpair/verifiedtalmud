import VerifiedTalmud.Catalog
/-! 76b:10–12. A true flag means the victim was able to climb out. The dispute of Rabbi Yehuda and the Sages about the snake is not modeled. Shmuel explains that no hand measure is stated for iron because it kills at any size. -/
namespace Talmud.HeldUnderWater
open Catalog

def paragraph10 : List String := ["רוצח", "שהכה", "את", "רעהו", "באבן", "או", "בברזל", "וכבש", "עליו", "לתוך", "המים", "או", "לתוך", "האור", "ואינו", "יכול", "לעלות", "משם", "ומת", "חייב"]
def paragraph11 : List String := ["דחפו", "לתוך", "המים", "או", "לתוך", "האור", "ויכול", "לעלות", "משם", "ומת", "פטור", "שיסה", "בו", "את", "הכלב", "שיסה", "בו", "את", "הנחש", "פטור", "השיך", "בו", "את", "הנחש", "רבי", "יהודה", "מחייב", "וחכמים", "פוטרין:"]
def paragraph12 : List String := ["גמ׳", "אמר", "שמואל", "מפני", "מה", "לא", "נאמרה", "יד", "בברזל", "שהברזל", "ממית", "בכל", "שהוא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev liable (canClimb : Bool) := !canClimb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 45).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 51).take 1 = ["שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 6 = ["ואינו", "יכול", "לעלות", "משם", "ומת", "חייב"] ∧
     (words.drop 26).take 5 = ["ויכול", "לעלות", "משם", "ומת", "פטור"]) ∧
    (liable c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 58).take 4 = ["שהברזל", "ממית", "בכל", "שהוא"]) ∧
    (1 ≤ s → 0 < s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HeldUnderWater

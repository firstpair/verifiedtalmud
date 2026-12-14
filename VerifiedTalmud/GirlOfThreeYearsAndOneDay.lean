import VerifiedTalmud.Catalog
/-! 55b:4–6. Age is counted in whole years and extra days; three years and one day is the threshold. The first flag marks the man, the second whether the partner is an adult. The man is executed and the minor girl is exempt. -/
namespace Talmud.GirlOfThreeYearsAndOneDay
open Catalog

def paragraph4 : List String := ["אמר", "רב", "יוסף", "תא", "שמע", "בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "ואם", "בא", "עליה", "יבם", "קנאה", "וחייבין", "עליה", "משום", "אשת", "איש"]
def paragraph5 : List String := ["ומטמאה", "את", "בועלה", "לטמא", "משכב", "תחתון", "כעליון", "ניסת", "לכהן", "אוכלת", "בתרומה", "בא", "עליה", "אחד", "מן", "הפסולים", "פסלה", "מן", "הכהונה"]
def paragraph6 : List String := ["ואם", "בא", "עליה", "אחד", "מכל", "העריות", "האמורות", "בתורה", "מומתין", "על", "ידה", "והיא", "פטורה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev betrothable (years days : Nat) : Bool := 3 < years || (years == 3 && 1 ≤ days)
abbrev executed (isMan adult : Bool) := isMan || adult

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 7 = ["בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה"]) ∧
    (betrothable 3 1 = true ∧ betrothable 3 0 = false ∧ betrothable 4 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 49).take 5 = ["מומתין", "על", "ידה", "והיא", "פטורה"]) ∧
    (executed true a = true ∧ executed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GirlOfThreeYearsAndOneDay

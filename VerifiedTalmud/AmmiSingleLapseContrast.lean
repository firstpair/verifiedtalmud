import VerifiedTalmud.Catalog
/-! 62b:2–6. Compare counting distinct categories with treating all categories as one under the suggested analogy. The following objection limits this analogy. Three categories grouped under Rabbi Ammi’s report count once. Two distinct ungrouped categories count twice, while repeating one still counts once. -/
namespace Talmud.AmmiSingleLapseContrast
open Catalog

def paragraph2 : List String := ["אמר", "מר", "חומר", "בשבת", "שהשבת", "עשה", "שתים", "כו'", "היכי", "דמי", "אילימא", "דעבד", "קצירה", "וטחינה", "דכוותה", "גבי", "שאר", "מצות", "דאכל", "חלב", "ודם", "הכא", "תרתי", "מיחייב", "והכא", "תרתי", "מיחייב"]
def paragraph3 : List String := ["אלא", "גבי", "שאר", "מצות", "דאינו", "חייב", "אלא", "אחת", "היכי", "דמי", "דאכל", "חלב", "וחלב", "דכוותה", "גבי", "שבת", "דעבד", "קצירה", "וקצירה", "הכא", "חדא", "מיחייב", "והכא", "חדא", "מיחייב"]
def paragraph4 : List String := ["והיינו", "דאמר", "ליה", "פוק", "תני", "לברא"]
def paragraph5 : List String := ["מאי", "קושיא", "דילמא", "לעולם", "אימא", "לך", "דעבד", "קצירה", "וטחינה", "מה", "שאין", "כן", "בשאר", "מצות", "אתאן", "לעבודת", "כוכבים", "כדרבי", "אמי", "דאמר", "ר'", "אמי", "זיבח", "וקיטר", "וניסך", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת"]
def paragraph6 : List String := ["לא", "מיתוקמא", "ליה", "בעבודת", "כוכבים", "דקתני", "סיפא", "חומר", "בשאר", "מצות", "שבשאר", "מצות", "שגג", "בלא", "מתכוין", "חייב"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def counted (distinctActs : Nat) (grouped : Bool) := if grouped then min 1 distinctActs else distinctActs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 76).take 1 = ["אמי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 12).take 2 = ["קצירה", "וטחינה"] ∧
     (words.drop 44).take 2 = ["קצירה", "וקצירה"] ∧
     (words.drop 75).take 2 = ["כדרבי", "אמי"]) ∧
    (counted n true < counted n false ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [counted] <;> omega

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 80).take 9 = ["זיבח", "וקיטר", "וניסך", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת"] ∧
     (words.drop 89).take 5 = ["לא", "מיתוקמא", "ליה", "בעבודת", "כוכבים"]) ∧
    (counted 3 true = 1 ∧ counted 2 false = 2 ∧ counted 1 false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmmiSingleLapseContrast

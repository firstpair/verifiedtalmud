import VerifiedTalmud.Catalog
/-! 5b:11–14. Your own you may not see; that of others and of the Temple you may. The first flag marks your own, the second leaven of others or of the Temple. He violates the prohibition where he accepted liability, not otherwise. The first flag marks a deposit, the second accepted liability. -/
namespace Talmud.HiddenLeavenAndGentileDeposits
open Catalog

def paragraph11 : List String := ["רבא", "אמר", "לעולם", "לא", "תיפוך", "וארישא", "קאי", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה", "אין", "לי", "אלא", "בנכרי", "שלא", "כיבשתו", "ואין", "שרוי", "עמך", "בחצר", "נכרי", "שכיבשתו", "ושרוי", "עמך", "בחצר", "מנין", "ת\"ל", "לא", "ימצא"]
def paragraph12 : List String := ["והאי", "תנא", "מיהדר", "אהיתירא", "ונסיב", "לה", "קרא", "לאיסורא", "משום", "שנאמר", "לך", "לך", "תרי", "זימני:"]
def paragraph13 : List String := ["אמר", "מר", "יכול", "יטמין", "ויקבל", "פקדונות", "מן", "הנכרים", "תלמוד", "לומר", "לא", "ימצא", "הא", "אמרת", "רישא", "שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה"]
def paragraph14 : List String := ["לא", "קשיא", "הא", "דקביל", "עליה", "אחריות", "הא", "דלא", "קביל", "עליה", "אחריות"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev forbiddenToSee (yours ofOthersOrTemple : Bool) := yours && !ofOthersOrTemple
abbrev violates (deposit acceptedLiability : Bool) := deposit && acceptedLiability

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "לעולם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 11 = ["שלך", "אי", "אתה", "רואה", "אבל", "אתה", "רואה", "של", "אחרים", "ושל", "גבוה"]) ∧
    (forbiddenToSee o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 79).take 9 = ["הא", "דקביל", "עליה", "אחריות", "הא", "דלא", "קביל", "עליה", "אחריות"]) ∧
    (violates true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HiddenLeavenAndGentileDeposits

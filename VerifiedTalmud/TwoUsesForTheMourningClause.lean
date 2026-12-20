import VerifiedTalmud.Catalog
/-! 20b:12. With one incision, both readings exclude losses confined to a house or ship. They part company exactly when the incision is for more than one death, the point that needs a separate derivation. Assign the local phrase a single use. Rabbi Yosei’s identification of the two forms of cutting allows the parallel verse to supply the death requirement, leaving the local wording for counting. -/
namespace Talmud.TwoUsesForTheMourningClause
open Catalog

def words : List String := ["והא", "אפיקתיה", "לביתו", "שנפל", "ולספינתו", "שטבעה", "בים"]
def context20bp11 : List String := ["רבי", "יוסי", "אומר", "מנין", "למשרט", "שריטה", "אחת", "על", "ה'", "מתים", "שהוא", "חייב", "על", "כל", "אחת", "ואחת", "ת\"ל", "לנפש", "לחייב", "על", "כל", "נפש", "ונפש"]
def context20bp10 : List String := ["והמשרט", "שריטה", "אחת", "וכו':", "ת\"ר", "(ויקרא", "יט,", "כח)", "ושרט", "יכול", "אפילו", "שרט", "על", "ביתו", "שנפל", "ועל", "ספינתו", "שטבעה", "בים", "ת\"ל", "(ויקרא", "יט,", "כח)", "לנפש", "אינו", "חייב", "אלא", "על", "המת", "בלבד", "ומנין", "למשרט", "חמש", "שריטות", "על", "מת", "אחד", "שהוא", "חייב", "על", "כל", "אחת", "ואחת", "ת\"ל", "ושרט", "לחייב", "על", "כל", "שריטה", "ושריטה"]
def context21ap1 : List String := ["קסבר", "רבי", "יוסי", "שריטה", "וגדידה", "אחת", "היא", "וכתיב", "התם", "למת"]


def allocation (parallel countHere : Bool) :=
  (parallel || !countHere, countHere)
def forOneCut (deaths : Nat) (perPerson : Bool) :=
  if perPerson then deaths else min 1 deaths

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context20bp11.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem pressure (d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context20bp10.drop 24).take 6 = ["אינו", "חייב", "אלא", "על", "המת", "בלבד"] ∧
     (context20bp11.drop 18).take 5 = ["לחייב", "על", "כל", "נפש", "ונפש"] ∧
     (words.drop 0).take 7 = ["והא", "אפיקתיה", "לביתו", "שנפל", "ולספינתו", "שטבעה", "בים"]) ∧
    (forOneCut d true ≠ forOneCut d false ↔ 1 < d) := by
  refine ⟨by decide, ?_⟩
  simp [forOneCut] <;> omega

theorem otherSource (p c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context20bp11.drop 18).take 5 = ["לחייב", "על", "כל", "נפש", "ונפש"] ∧
     (context21ap1.drop 3).take 7 = ["שריטה", "וגדידה", "אחת", "היא", "וכתיב", "התם", "למת"] ∧
     (words.drop 0).take 2 = ["והא", "אפיקתיה"]) ∧
    (allocation p c = (true,true) ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.TwoUsesForTheMourningClause

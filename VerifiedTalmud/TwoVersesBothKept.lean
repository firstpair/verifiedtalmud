import VerifiedTalmud.Catalog
/-! 19b:11–13. A true flag places the offering at the south side. Placing it at the west keeps only one verse, as the paragraph says. Let n and s be the parts of the altar width w lying north and south. The view leaves no part in the south. -/
namespace Talmud.TwoVersesBothKept
open Catalog

def paragraph11 : List String := ["רבי", "אליעזר", "אומר", "יכול", "יגישנה", "למערבה", "של", "קרן", "(או)", "לדרומה", "של", "קרן", "אמרת", "כל", "מקום", "שאתה", "מוצא", "שתי", "מקראות", "אחד", "מקיים", "עצמו", "ומקיים", "חבירו", "ואחד", "מקיים", "עצמו", "ומבטל", "את", "חבירו", "מניחין", "את", "שמקיים", "עצמו", "ומבטל", "חבירו", "ותופשין", "את", "שמקיים", "עצמו", "ומקיים", "חבירו"]
def paragraph12 : List String := ["שכשאתה", "אומר", "לפני", "ה'", "במערב", "בטלתה", "אל", "פני", "המזבח", "בדרום", "וכשאתה", "אומר", "אל", "פני", "המזבח", "בדרום", "קיימתה", "לפני", "ה'"]
def paragraph13 : List String := ["והיכא", "קיימתה", "אמר", "רב", "אשי", "קסבר", "האי", "תנא", "כוליה", "מזבח", "בצפון", "קאי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev versesKept (south : Bool) : Nat := if south then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  if p = «rav-ashi» then decide ((words.drop 64).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 47).take 5 = ["בטלתה", "אל", "פני", "המזבח", "בדרום"]) ∧
    (versesKept s = 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n s w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 69).take 4 = ["כוליה", "מזבח", "בצפון", "קאי"]) ∧
    (n + s = w → s = 0 → n = w) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoVersesBothKept

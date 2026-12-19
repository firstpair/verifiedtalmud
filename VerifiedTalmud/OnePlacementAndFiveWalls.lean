import VerifiedTalmud.Catalog
/-! 37b:8, 37b:12–13, 37b:16. For readings such as Rabbi Yishmael’s, take Beit Hillel’s sin offering as the source of the one-placement minimum on the outer altar. In the discussion opened by Rav Huna the alternative explanation adds one to the written count and subtracts one from the spoken. After four ideal placements one remains indispensable. In the reply over the page allocate one unit to the command itself and another to roofing. Three remain before the traditional reduction of the third wall. -/
namespace Talmud.OnePlacementAndFiveWalls
open Catalog

def paragraph8 : List String := ["וכל", "הנך", "תנאי", "דמפקי", "ליה", "להאי", "דם", "זבחיך", "ישפך", "לדרשא", "אחרינא", "האי", "כל", "הניתנין", "על", "מזבח", "החיצון", "שנתנן", "מתנה", "אחת", "שכיפר", "מנא", "להו", "סברי", "להו", "כבית", "הלל", "דאמרי", "אף", "חטאת", "שנתנה", "מתנה", "אחת", "כיפר", "וילפינן", "כולהו", "מחטאת:"]
def paragraph12 : List String := ["ואימא", "כולהו", "למצוה", "כפרה", "בכדי", "לא", "אשכחן"]
def paragraph13 : List String := ["ואיבעית", "אימא", "היינו", "טעמא", "דבית", "הלל", "אהני", "מקרא", "ואהני", "מסורת", "אהני", "מקרא", "לטפויי", "חדא", "ואהני", "מסורת", "לבצורי", "חדא"]
def paragraph16 : List String := ["אלא", "מעתה", "(ויקרא", "כג,", "מב)", "בסכת", "בסכת", "בסוכות", "אהני", "מקרא", "ואהני", "מסורת", "חמשא", "דפנתא", "בעי", "למיעבד"]

def words : List String := paragraph8 ++ paragraph12 ++ paragraph13 ++ paragraph16
def context37bp6 : List String := ["אלא", "לרבי", "ישמעאל", "דמוקי", "ליה", "כוליה", "בבכור", "מעשר", "ופסח", "דלא", "קריבה", "תמורתן", "מנא", "ליה", "מעשר", "גמר", "עברה", "עברה", "מבכור"]
def context37bp9 : List String := ["והחטאת", "שתי", "מתנות:", "אמר", "רב", "הונא", "מ\"ט", "דב\"ש"]
def context37bp10 : List String := ["(ויקרא", "ד,", "ז)", "קרנות", "קרנות", "קרנות", "הרי", "כאן", "שש", "ארבעה", "למצוה", "ושתים", "לעכב"]
def context37bp11 : List String := ["ובית", "הלל", "קרנת", "קרנת", "קרנות", "הרי", "כאן", "ארבע", "שלש", "למצוה", "ואחת", "לעכב"]
def context38ap1 : List String := ["התם", "חד", "קרא", "כוליה", "לגופיה", "וחד", "לסככה", "אתאי", "הלכתא", "וגרעתה", "לשלישית", "ואוקימתה", "אטפח"]
def sufficient (applications essential : Nat) := decide (essential ≤ applications)
def walls (count : Nat) := count - 1 - 1
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context37bp6.drop 1).take 2 = ["לרבי", "ישמעאל"]) else
  if p = «rav-huna» then decide ((context37bp9.drop 3).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem sinOffering (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 6 = ["אף", "חטאת", "שנתנה", "מתנה", "אחת", "כיפר"]) ∧
    (sufficient n 1 = true ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]; omega

theorem middleCount  :
    (inPassage «rav-huna» = true ∧
     (words.drop 40).take 4 = ["כפרה", "בכדי", "לא", "אשכחן"] ∧
     (words.drop 54).take 8 = ["אהני", "מקרא", "לטפויי", "חדא", "ואהני", "מסורת", "לבצורי", "חדא"]) ∧
    (((context37bp10.drop 6).take 3 = ["הרי", "כאן", "שש"] ∧ (context37bp11.drop 5).take 3 = ["הרי", "כאן", "ארבע"]) ∧ (4 + 1 = 6 - 1 ∧ (6 - 1) - 4 = 1 ∧ sufficient 0 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem remainingWalls  :
    ((words.drop 74).take 4 = ["חמשא", "דפנתא", "בעי", "למיעבד"]) ∧
    (((context38ap1.drop 1).take 6 = ["חד", "קרא", "כוליה", "לגופיה", "וחד", "לסככה"]) ∧ (walls 5 = 3 ∧ walls 5 ≠ 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnePlacementAndFiveWalls

import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 165b:7–12. The flag distinguishes one court from two. He inclines to join them in either case. If witnesses are joined, as Rabbi Natan holds, judges certainly are. On the other view the answer depends on Rabbi Yirmeya’s inclination. -/
namespace Talmud.CourtsJoinedForTestimony
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "אנן", "הכי", "מתנינן", "לה", "דשלחו", "ליה", "חברייא", "לרבי", "ירמיה", "שנים", "שהעידו", "אחד", "בבית", "דין", "זה", "ואחד", "בבית", "דין", "זה", "מהו", "שיבואו", "בית", "דין", "אצל", "בית", "דין", "ויצטרפו"]
def paragraph8 : List String := ["אליבא", "דתנא", "קמא", "דר'", "נתן", "לא", "תיבעי", "לך", "דאפילו", "בחד", "בית", "דינא", "נמי", "לא", "מצטרפי", "אלא", "כי", "תיבעי", "לך", "אליבא", "דר'", "נתן", "בחד", "בי", "דינא", "הוא", "דמצטרפי", "אבל", "בתרי", "בי", "דינא", "לא", "מצטרפי", "או", "דלמא", "לא", "שנא"]
def paragraph9 : List String := ["ושלח", "להו", "אני", "איני", "כדיי", "שאתם", "שלחתם", "לי", "אלא", "כך", "דעת", "תלמידכם", "נוטה", "שיצטרפו"]
def paragraph10 : List String := ["מר", "בר", "חייא", "אמר", "הכי", "שלחו", "ליה", "שנים", "שהעידו", "בב\"ד", "זה", "וחזרו", "והעידו", "בב\"ד", "זה", "מהו", "שיבוא", "אחד", "מכל", "ב\"ד", "ויצטרפו"]
def paragraph11 : List String := ["אליבא", "דר'", "נתן", "לא", "תיבעי", "לך", "השתא", "עדים", "מצרפינן", "דייני", "מיבעיא", "אלא", "כי", "תיבעי", "לך", "אליבא", "דת\"ק", "דר'", "נתן", "עדים", "הוא", "דלא", "מצרפינן", "אבל", "דייני", "מצרפינן", "או", "דלמא", "ל\"ש"]
def paragraph12 : List String := ["שלח", "להו", "אני", "איני", "כדיי", "שאתם", "שלחתם", "לי", "אלא", "כך", "דעת", "תלמידכם", "נוטה", "שיצטרפו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev joined (_twoCourts : Bool) := true
abbrev judgesJoin (witnessesJoin inclination : Bool) := witnessesJoin || inclination

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 9).take 2 = ["לרבי", "ירמיה"]) else
  if p = «mar-b-hiyya» then decide ((words.drop 80).take 3 = ["מר", "בר", "חייא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 33).take 2 = ["נתן", "לא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «mar-b-hiyya» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 75).take 5 = ["כך", "דעת", "תלמידכם", "נוטה", "שיצטרפו"]) ∧
    (joined c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «mar-b-hiyya» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 107).take 5 = ["השתא", "עדים", "מצרפינן", "דייני", "מיבעיא"]) ∧
    (judgesJoin true i = true ∧ (judgesJoin false i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.CourtsJoinedForTestimony

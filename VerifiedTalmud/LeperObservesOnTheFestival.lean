import VerifiedTalmud.Catalog
/-! 14b:18–20. During the days of his impurity the leper observes his status; the second flag marks the Festival, which does not change it. A High Priest, for whom every day is like a Festival, observes leprosy, so a leper observes it on the Festival; the first flag marks the days of impurity. -/
namespace Talmud.LeperObservesOnTheFestival
open Catalog

def paragraph18 : List String := ["מצורע", "מהו", "שינהיג", "צרעתו", "ברגל", "אמר", "אביי", "תא", "שמע", "והנזיר", "והמצורע", "מטומאתו", "לטהרתו", "הא", "בימי", "טומאתו", "נהיג"]
def paragraph19 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "בימי", "טומאתו", "דלא", "נהיג", "אבל", "לטהרתו", "ניגזור", "שמא", "ישהה", "קרבנותיו", "קמ\"ל"]
def paragraph20 : List String := ["אמר", "רבא", "ת\"ש", "(ויקרא", "יג,", "מה)", "והצרוע", "לרבות", "כהן", "גדול", "והא", "כה\"ג", "דכל", "השנה", "כרגל", "לכולי", "עלמא", "דמי", "דתנן", "כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "שמע", "מינה", "נוהג", "צרעתו", "ברגל", "שמע", "מינה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev observes (impureDays festival : Bool) := impureDays

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 3 = ["אמר", "אביי", "תא"]) else
  if p = «rava» then decide ((words.drop 33).take 3 = ["אמר", "רבא", "ת\"ש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["הא", "בימי", "טומאתו", "נהיג"]) ∧
    (observes true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 60).take 5 = ["נוהג", "צרעתו", "ברגל", "שמע", "מינה"]) ∧
    (observes i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LeperObservesOnTheFestival

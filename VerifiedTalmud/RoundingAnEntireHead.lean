import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 57b:8. Rav Huna and Rav Adda bar Ahava are reported to include a full shave. Test the act separately from the disputed responsibility of the person rounding. Keep the initial suggestion of a dispute distinct from the later answer on 58a. For a complete shave the need to address the prohibition of rounding depends on including that act in its scope. -/
namespace Talmud.RoundingAnEntireHead
open Catalog

def words : List String := ["לימא", "הקפת", "כל", "הראש", "תנאי", "היא", "דתנו", "רבנן", "(ויקרא", "יד,", "ט)", "ראשו", "מה", "תלמוד", "לומר", "לפי", "שנאמר", "לא", "תקיפו", "פאת", "ראשכם"]
def context57bp6 : List String := ["מכדי", "תרוייהו", "סבירא", "הקפת", "כל", "הראש", "שמה", "הקפה", "במאי", "קמיפלגי", "רב", "הונא", "סבר", "(ויקרא", "יט,", "כז)", "לא", "תקיפו", "פאת", "ראשכם", "ולא", "תשחית", "[את]", "פאת", "זקנך", "כל", "שיש", "לו", "השחתה", "יש", "לו", "הקפה", "והני", "נשי", "הואיל", "וליתנהו", "בהשחתה", "ליתנהו", "נמי", "בהקפה"]
def context57bp7 : List String := ["ורב", "אדא", "בר", "אהבה", "סבר", "אחד", "המקיף", "ואחד", "הניקף", "במשמע", "ואיתקש", "מקיף", "לניקף", "כל", "היכא", "דניקף", "מיחייב", "מקיף", "נמי", "מיחייב", "והאי", "קטן", "הואיל", "והוא", "גופיה", "לאו", "בר", "עונשין", "הוא", "דמיחייב", "מקיף", "נמי", "לא", "מיחייב"]
def context58ap1 : List String := ["יכול", "אף", "מצורע", "כן", "ת\"ל", "ראשו", "ותניא", "אידך", "ראשו", "מה", "ת\"ל", "לפי", "שנאמר", "גבי", "נזיר", "(במדבר", "ו,", "ה)", "תער", "לא", "יעבור", "על", "ראשו", "יכול", "אף", "נזיר", "מצורע", "כן", "ת\"ל", "ראשו"]
def context58ap5 : List String := ["אלא", "דכ\"ע", "הקפת", "כל", "הראש", "שמה", "הקפה", "ומאן", "דמוקים", "לקרא", "למידחי", "ל\"ת", "ועשה", "לאו", "גרידא", "מנליה"]


def covered (whole includesWhole : Bool) := !whole || includesWhole
def reaches (coveredAct responsible : Bool) := coveredAct && responsible

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context57bp6.drop 10).take 2 = ["רב", "הונא"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context57bp7.drop 0).take 4 = ["ורב", "אדא", "בר", "אהבה"]) else
  false

theorem question (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (context57bp6.drop 3).take 5 = ["הקפת", "כל", "הראש", "שמה", "הקפה"] ∧
     (words.drop 0).take 6 = ["לימא", "הקפת", "כל", "הראש", "תנאי", "היא"]) ∧
    (reaches (covered true true) a ≠ reaches (covered true true) b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem exceptionalCase (h : Bool) :
    ((context58ap1.drop 0).take 6 = ["יכול", "אף", "מצורע", "כן", "ת\"ל", "ראשו"] ∧
     (context58ap5.drop 0).take 7 = ["אלא", "דכ\"ע", "הקפת", "כל", "הראש", "שמה", "הקפה"] ∧
     (words.drop 11).take 4 = ["ראשו", "מה", "תלמוד", "לומר"] ∧
     (words.drop 17).take 4 = ["לא", "תקיפו", "פאת", "ראשכם"]) ∧
    (covered true h ≠ covered false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RoundingAnEntireHead

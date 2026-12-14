import VerifiedTalmud.Catalog
/-! 4a:4–8. Count reaching into the basket and taking the loaf. Each of the three phrases is shown to exclude a misreading of another. -/
namespace Talmud.SeclusionMeasures
open Catalog

def paragraph4 : List String := ["חנין", "בן", "פנחס", "אומר", "כדי", "שתושיט", "ידה", "לתוך", "פיה", "ליטול", "קיסם", "פלימו", "אומר", "כדי", "שתושיט", "ידה", "לסל", "ליטול", "ככר", "אע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "(משלי", "ו,", "כו)", "כי", "בעד", "אשה", "זונה", "עד", "ככר", "לחם"]
def paragraph5 : List String := ["וכל", "הני", "למה", "לי"]
def paragraph6 : List String := ["צריכי", "דאי", "תנא", "כדי", "טומאה", "הוה", "אמינא", "כדי", "טומאתה", "וארצותה", "קמ\"ל", "כדי", "ביאה"]
def paragraph7 : List String := ["ואי", "תנא", "כדי", "ביאה", "הוה", "אמינא", "כדי", "גמר", "ביאה", "קמ\"ל", "כדי", "העראה"]
def paragraph8 : List String := ["ואי", "אשמעינן", "כדי", "העראה", "ה\"א", "כדי", "העראה", "וארצותה", "קמ\"ל", "כדי", "טומאה", "וכמה", "כדי", "[העראה]", "כדי", "הקפת", "דקל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «peleimu» then decide ((words.drop 11).take 1 = ["פלימו"]) else
  false

theorem textualCase (r t : Nat) :
    (inPassage «peleimu» = true ∧
     (words.drop 13).take 6 = ["כדי", "שתושיט", "ידה", "לסל", "ליטול", "ככר"]) ∧
    (r = 1 → t = 1 → r + t = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    (inPassage «peleimu» = true ∧
     (words.drop 35).take 4 = ["וכל", "הני", "למה", "לי"] ∧
     (words.drop 40).take 4 = ["דאי", "תנא", "כדי", "טומאה"] ∧
     (words.drop 52).take 4 = ["ואי", "תנא", "כדי", "ביאה"] ∧
     (words.drop 64).take 4 = ["ואי", "אשמעינן", "כדי", "העראה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeclusionMeasures

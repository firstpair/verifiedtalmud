import VerifiedTalmud.Catalog
/-! 111b:16–18. Each barren tree in Eretz Yisrael yields the load of two donkeys; three such trees yield six loads. A hint of the eyes, sweeter than wine, and a show of the teeth, sweeter than milk: when both are given the count is two. -/
namespace Talmud.VineAndFoalOfTheLand
open Catalog

def paragraph16 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "מאי", "דכתיב", "(בראשית", "מט,", "יא)", "אוסרי", "לגפן", "עירה", "אין", "לך", "כל", "גפן", "וגפן", "שבא\"י", "שאין", "צריך", "עיר", "אחת", "לבצור", "(בראשית", "מט,", "יא)", "ולשורקה", "בני", "אתונו", "אין", "לך", "כל", "אילן", "סרק", "שבא\"י", "שאינו", "מוציא", "משוי", "שתי", "אתונות", "ושמא", "תאמר", "אין", "בו", "יין", "ת\"ל", "(בראשית", "מט,", "יא)", "כבס", "ביין", "לבושו", "ושמא", "תאמר", "אינו", "אדום", "ת\"ל", "ודם", "ענב", "תשתה", "חמר"]
def paragraph17 : List String := ["ושמא", "תאמר", "אינו", "מרוה", "ת\"ל", "סותה", "ושמא", "תאמר", "אין", "בו", "טעם", "ת\"ל", "חכלילי", "עינים", "מיין", "כל", "חיך", "שטועמו", "אומר", "לי", "לי", "ושמא", "תאמר", "לנערים", "יפה", "ולזקנים", "אינו", "יפה", "ת\"ל", "ולבן", "שנים", "מחלב", "אל", "תיקרי", "לבן", "שינים", "אלא", "לבן", "שנים"]
def paragraph18 : List String := ["פשטיה", "דקרא", "במאי", "כתיב", "כי", "אתא", "רב", "דימי", "אמר", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "רמוז", "בעיניך", "דבסים", "מחמרא", "ואחוי", "לי", "שיניך", "דבסים", "מחלבא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev loads (barrenTrees : Nat) : Nat := 2 * barrenTrees
abbrev sweeter (eyes teeth : Bool) : Nat := (if eyes then 1 else 0) + (if teeth then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 36).take 5 = ["שאינו", "מוציא", "משוי", "שתי", "אתונות"]) ∧
    (t = 3 → loads t = 6) := by
  refine ⟨by decide, ?_⟩
  unfold loads
  omega

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 118).take 9 = ["רמוז", "בעיניך", "דבסים", "מחמרא", "ואחוי", "לי", "שיניך", "דבסים", "מחלבא"]) ∧
    (sweeter true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VineAndFoalOfTheLand

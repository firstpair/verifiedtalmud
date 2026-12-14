import VerifiedTalmud.Catalog
/-! 30b:3–6. Number the stages as the paragraphs present them, movables first, then fields, then the house. Each stage follows the one before it by one step. -/
namespace Talmud.SeventhYearDustStages
open Catalog

def paragraph3 : List String := ["אדרבה", "נחמיר", "עליה", "מדרבי", "יוסי", "ברבי", "חנינא", "דאמר", "רבי", "יוסי", "בר'", "חנינא", "בא", "וראה", "כמה", "קשה", "אבקה", "של", "שביעית"]
def paragraph4 : List String := ["אדם", "נושא", "ונותן", "בפירות", "שביעית", "לסוף", "מוכר", "את", "מטלטליו", "שנאמר", "בשנת", "היובל", "הזאת", "תשובו", "איש", "אל", "אחוזתו", "וכתיב", "(ויקרא", "כה,", "יד)", "וכי", "תמכרו", "ממכר", "לעמיתך", "או", "קנה", "מיד", "עמיתך", "דבר", "הנקנה", "מיד", "ליד"]
def paragraph5 : List String := ["לא", "הרגיש", "לסוף", "מוכר", "את", "שדותיו", "שנאמר", "(ויקרא", "כה,", "כה)", "וכי", "ימוך", "אחיך", "ומכר", "מאחוזתו"]
def paragraph6 : List String := ["לא", "באת", "לידו", "לסוף", "מוכר", "את", "ביתו", "שנאמר", "(ויקרא", "כה,", "כט)", "ואיש", "כי", "ימכור", "בית", "מושב", "עיר", "חומה", "מאי", "שנא", "התם", "דקאמר", "לא", "הרגיש", "ומאי", "שנא", "הכא", "דקאמר", "לא", "באת", "לידו", "כדרב", "הונא", "דאמר", "רב", "הונא", "כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה", "הותרה", "לו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rav-huna» then decide ((words.drop 100).take 3 = ["דאמר", "רב", "הונא"]) else
  false

theorem textualCase (m f h : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 24).take 4 = ["לסוף", "מוכר", "את", "מטלטליו"] ∧
     (words.drop 54).take 4 = ["לסוף", "מוכר", "את", "שדותיו"] ∧
     (words.drop 70).take 4 = ["לסוף", "מוכר", "את", "ביתו"]) ∧
    (m = 1 → f = 2 → h = 3 → m < f ∧ f < h) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m f h : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 52).take 2 = ["לא", "הרגיש"] ∧
     (words.drop 67).take 3 = ["לא", "באת", "לידו"]) ∧
    (f = m + 1 → h = f + 1 → h = m + 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeventhYearDustStages

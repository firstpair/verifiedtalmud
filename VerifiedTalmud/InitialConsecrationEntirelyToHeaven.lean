import VerifiedTalmud.Catalog
/-! 54b:9–11. The flags say the item was consecrated from the outset and belongs entirely to Heaven. Like a non-kosher animal, such an item is subject to misuse. Offerings of lesser sanctity, since the owners have a share in them, are not subject to misuse. Rabbi Elazar asks what “initial consecration” excludes, and Rav Ashi asks Ravina whether a non-kosher animal is consecrated from the outset at all. -/
namespace Talmud.InitialConsecrationEntirelyToHeaven
open Catalog

def paragraph9 : List String := ["תני", "תנא", "קמיה", "דרבי", "אלעזר", "(ויקרא", "כז,", "כז)", "ואם", "בבהמה", "הטמאה", "ופדה", "בערכך", "מה", "בהמה", "טמאה", "מיוחדת", "שתחילתה", "הקדש", "וכולה", "לשמים", "ומועלין", "בה", "אף", "כל", "שתחילתה", "הקדש", "וכולה", "לשמים", "מועלין", "בה"]
def paragraph10 : List String := ["אמר", "ליה", "ר'", "אלעזר", "לתנא", "בשלמא", "כולה", "לשמים", "למעוטי", "קדשים", "קלים", "כיון", "דאית", "להו", "לבעלים", "בגוייהו", "לית", "בהו", "מעילה", "אלא", "תחילת", "הקדש", "למעוטי", "מאי", "תחילת", "הקדש", "הוא", "דאית", "ביה", "מעילה", "סוף", "הקדש", "לית", "ביה", "מעילה", "דלמא", "לענין", "חומש", "קאמרת", "וכרבי", "יהושע", "בן", "לוי", "אמר", "ליה", "אין", "הכי", "קאמינא"]
def paragraph11 : List String := ["אמר", "ליה", "רב", "אשי", "לרבינא", "בהמה", "טמאה", "בתחילת", "הקדש", "איתא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev misuse (initialConsecration entirelyToHeaven : Bool) : Bool := initialConsecration && entirelyToHeaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["קמיה", "דרבי", "אלעזר"]) else
  if p = «rav-ashi» then decide ((words.drop 79).take 5 = ["אמר", "ליה", "רב", "אשי", "לרבינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 81).take 4 = ["רב", "אשי", "לרבינא", "בהמה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 10 = ["מה", "בהמה", "טמאה", "מיוחדת", "שתחילתה", "הקדש", "וכולה", "לשמים", "ומועלין", "בה"]) ∧
    (misuse true true = true ∧ misuse i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 36).take 6 = ["בשלמא", "כולה", "לשמים", "למעוטי", "קדשים", "קלים"]) ∧
    (misuse true false = false ∧ misuse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InitialConsecrationEntirelyToHeaven

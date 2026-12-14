import VerifiedTalmud.Catalog
/-! 19b:2–5. Yes, even in the marketplace, as Rav Yehuda says in the name of Rav: a Torah prohibition sets dignity aside. The path is a beit haperas, which is rabbinic, as the statements of Shmuel and of Rav show. Rav Yehuda bar Ashi, who reports Rav’s, has no catalog entry. -/
namespace Talmud.DignityAndTheDisgraceOfTheName
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "המוצא", "כלאים", "בבגדו", "פושטן", "אפי'", "בשוק", "מ\"ט", "(משלי", "כא,", "ל)", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'", "כ\"מ", "שיש", "חלול", "השם", "אין", "חולקין", "כבוד", "לרב"]
def paragraph3 : List String := ["מתיבי", "קברו", "את", "המת", "וחזרו", "ולפניהם", "ב'", "דרכים", "אחת", "טהורה", "ואחת", "טמאה", "בא", "בטהורה", "באין", "עמו", "בטהורה", "בא", "בטמאה", "באין", "עמו", "בטמאה", "משום", "כבודו", "אמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "לנגד", "ה'"]
def paragraph4 : List String := ["תרגמה", "רבי", "אבא", "בבית", "הפרס", "דרבנן"]
def paragraph5 : List String := ["דאמר", "רב", "יהודה", "אמר", "שמואל", "מנפח", "אדם", "בית", "הפרס", "והולך", "ואמר", "רב", "יהודה", "בר", "אשי", "משמיה", "דרב", "בית", "הפרס", "שנדש", "טהור"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev setsDignityAside (prohibition torahLevel : Bool) : Bool := prohibition && torahLevel

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "המוצא"]) else
  if p = «rabbi-abba» then decide ((words.drop 63).take 3 = ["תרגמה", "רבי", "אבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 72).take 3 = ["אמר", "שמואל", "מנפח"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["המוצא", "כלאים", "בבגדו", "פושטן"]) ∧
    (setsDignityAside true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 63).take 6 = ["תרגמה", "רבי", "אבא", "בבית", "הפרס", "דרבנן"]) ∧
    (setsDignityAside true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DignityAndTheDisgraceOfTheName

import VerifiedTalmud.Catalog
/-! 85b:1–3. The flag records reciting the blessing over the Torah first. The flag records making oneself small for Torah in this world. The condition is taken as the only one considered. -/
namespace Talmud.TorahBlessingAndHumility
open Catalog

def paragraph1 : List String := ["אמרו", "חכמים", "ולא", "פירשוהו", "אמרו", "נביאים", "ולא", "פירשוהו", "עד", "שפירשו", "הקב\"ה", "בעצמו", "שנאמר", "(ירמיהו", "ט,", "יב)", "ויאמר", "ה'", "על", "עזבם", "את", "תורתי", "אשר", "נתתי", "לפניהם", "אמר", "רב", "יהודה", "אמר", "רב", "שלא", "ברכו", "בתורה", "תחילה"]
def paragraph2 : List String := ["אמר", "רב", "חמא", "מאי", "דכתיב", "(משלי", "יד,", "לג)", "בלב", "נבון", "תנוח", "חכמה", "ובקרב", "כסילים", "תודע", "בלב", "נבון", "תנוח", "חכמה", "זה", "ת\"ח", "בן", "ת\"ח", "ובקרב", "כסילים", "תודע", "זה", "ת\"ח", "בן", "ע\"ה", "אמר", "עולא", "היינו", "דאמרי", "אינשי", "אסתירא", "בלגינא", "קיש", "קיש", "קריא"]
def paragraph3 : List String := ["אמר", "ליה", "ר'", "ירמיה", "לר'", "זירא", "מאי", "דכתיב", "(איוב", "ג,", "יט)", "קטן", "וגדול", "שם", "הוא", "ועבד", "חפשי", "מאדניו", "אטו", "לא", "ידעינן", "דקטן", "וגדול", "שם", "הוא", "אלא", "כל", "המקטין", "עצמו", "על", "דברי", "תורה", "בעוה\"ז", "נעשה", "גדול", "לעוה\"ב", "וכל", "המשים", "עצמו", "כעבד", "על", "דברי", "תורה", "בעוה\"ז", "נעשה", "חפשי", "לעוה\"ב"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev blessedFirst (b : Bool) := b
abbrev nextWorld (humbleHere : Bool) := humbleHere

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 28).take 3 = ["אמר", "רב", "שלא"]) else
  if p = «ulla» then decide ((words.drop 65).take 1 = ["עולא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 77).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 79).take 1 = ["זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 30).take 4 = ["שלא", "ברכו", "בתורה", "תחילה"]) ∧
    (blessedFirst b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 100).take 10 = ["כל", "המקטין", "עצמו", "על", "דברי", "תורה", "בעוה\"ז", "נעשה", "גדול", "לעוה\"ב"]) ∧
    (nextWorld h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TorahBlessingAndHumility

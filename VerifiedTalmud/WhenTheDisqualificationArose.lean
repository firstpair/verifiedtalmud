import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40b:1, 40b:6. Rav Ḥiyya son of Rav Huna cites the baraita in Rava’s name. Compare Rabbi Yehuda’s three exclusions with Rabbi Shimon’s inclusions only for an offering already brought up. The earlier-defect category is outside this first comparison. Model the examples of night slaughter, spilled blood and blood taken outside as defects in the sacred procedure. Use a prior ineligibility to represent the contrasting class in Rabbi Shimon’s reply. -/
namespace Talmud.WhenTheDisqualificationArose
open Catalog

def paragraph1 : List String := ["פרט", "לנשחטה", "בלילה", "ושנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים", "שאם", "עלתה", "תרד"]
def paragraph6 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו"]
def context40ap19 : List String := ["אמר", "רב", "חייא", "בריה", "דרב", "הונא", "משמיה", "דרבא", "תניא", "דמסייע", "ליה", "לר'", "יוחנן", "ר'", "יהודה", "אומר", "(ויקרא", "ו,", "ב)", "זאת", "תורת", "העולה", "היא", "העולה", "הרי", "אלו", "ג'", "מיעוטין"]
def context40bp2 : List String := ["רבי", "שמעון", "אומר", "עולה", "אין", "לי", "אלא", "עולה", "כשרה", "מנין", "לרבות", "שנשחטה", "בלילה", "ושנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים", "והלן", "והיוצא", "והטמא", "והנותר", "ושנשחט", "חוץ", "לזמנו", "וחוץ", "למקומו"]
def context40bp4 : List String := ["ת\"ל", "(ויקרא", "ו,", "ב)", "זאת", "תורת", "העולה", "ריבה", "תורה", "אחת", "לכל", "העולין", "שאם", "עלו", "לא", "ירדו"]
def context40bp5 : List String := ["יכול", "שאני", "מרבה", "את", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "ואתנן", "והמחיר", "והכלאים", "והטרפה", "ויוצא", "דופן", "ת\"ל", "זאת"]
def context41ap1 : List String := ["אחר", "שריבה", "הכתוב", "ומיעט", "אמרת", "מרבה", "אני", "את", "אלו", "שהיה", "פסולן", "בקדש", "ומוציא", "אני", "את", "אלו", "שלא", "היה", "פסולן", "בקדש"]
def words : List String := paragraph1 ++ paragraph6

inductive Defect where
  | night | spilled | beyond | earlier
  deriving DecidableEq
def stays (shimon : Bool) : Defect → Bool
  | .earlier => false
  | _ => shimon

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-huna» then decide ((context40ap19.drop 1).take 5 = ["רב", "חייא", "בריה", "דרב", "הונא"]) else
  if p = «rava» then decide ((context40ap19.drop 6).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context40ap19.drop 14).take 2 = ["יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((context40bp2.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem three (d : Defect) :
    (inPassage «rav-hiyya-b-rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context40bp4.drop 12).take 4 = ["שאם", "עלו", "לא", "ירדו"] ∧
     (words.drop 0).take 9 = ["פרט", "לנשחטה", "בלילה", "ושנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים"]) ∧
    (d ≠ .earlier → stays false d = false ∧ stays true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem criterion (d : Defect) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context40bp5.drop 10).take 4 = ["והכלאים", "והטרפה", "ויוצא", "דופן"] ∧
     (context41ap1.drop 9).take 3 = ["שהיה", "פסולן", "בקדש"] ∧
     (words.drop 12).take 8 = ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו"]) ∧
    (stays true d = false ↔ d = .earlier) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhenTheDisqualificationArose

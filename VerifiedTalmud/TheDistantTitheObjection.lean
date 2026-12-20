import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:11. In Rav Mesharshiyya son of Rav Idi’s proposal, knowing the quantity could support the concern. The objection assumes a trustworthy participant avoids separating from a distant lot. With that premise the proposed distinction disappears. Rav Ashi asks instead about the owner correcting this very lot. The authority of the owner follows here from Abba Elazar ben Gamla’s comparison, indexed with the parallel forms Gomel and Gimmel. Under this presumption residual concern depends on whether the amount is fixed. -/
namespace Talmud.TheDistantTitheObjection
open Catalog

def words : List String := ["וכי", "נחשדו", "חברים", "לתרום", "שלא", "מן", "המוקף"]
def context30bp10 : List String := ["אלא", "אמר", "רב", "משרשיא", "בריה", "דרב", "אידי", "הכי", "קאמר", "ישראל", "שאמר", "לבן", "לוי", "מעשר", "לאביך", "בידי", "הילך", "דמיו", "אין", "חוששין", "שמא", "עשאו", "אביו", "תרומת", "מעשר", "על", "מקום", "אחר", "כור", "מעשר", "לאביך", "בידי", "והילך", "דמיו", "חוששין", "שמא", "עשאו", "אביו", "תרומת", "מעשר", "על", "מקום", "אחר"]
def context30bp12 : List String := ["אלא", "אמר", "רב", "אשי", "ה\"ק", "בן", "ישראל", "שאמר", "ללוי", "כך", "אמר", "לי", "אבא", "מעשר", "לך", "בידי", "או", "מעשר", "לאביך", "בידי", "חוששין", "לתרומת", "מעשר", "שבו", "כיון", "דלא", "קיץ", "לא", "הוה", "מתקן", "ליה", "בעל", "הבית", "כור", "מעשר", "לך", "בידי", "או", "כור", "מעשר", "לאביך", "בידי", "אין", "חוששין", "לתרומת", "מעשר", "שבו", "כיון", "דקיץ", "תקוני", "תקניה", "בעל", "הבית"]
def context30bp13 : List String := ["וכי", "יש", "לו", "רשות", "לבעה\"ב", "לתרום", "תרומת", "מעשר", "אין", "אבא", "אלעזר", "בן", "גמלא", "היא", "דתניא", "אבא", "אלעזר", "בן", "גמלא", "אומר", "(במדבר", "יח,", "כז)", "ונחשב", "לכם", "תרומתכם"]
def context31ap1 : List String := ["בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "גדולה", "ואחת", "תרומת", "מעשר", "כשם", "שתרומה", "גדולה", "ניטלת", "באומד", "ובמחשבה", "כך", "תרומת", "מעשר", "ניטלת", "באומד", "ובמחשבה", "וכשם", "שיש", "לו", "רשות", "לבעל", "הבית", "לתרום", "תרומה", "גדולה", "כך", "יש", "לו", "רשות", "לבעל", "הבית", "לתרום", "תרומת", "מעשר:"]


def earlier (quantityKnown trusted : Bool) := quantityKnown && !trusted
def revised (authority quantityKnown : Bool) := !(authority && quantityKnown)

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya-b-rav-idi» then decide ((context30bp10.drop 2).take 5 = ["רב", "משרשיא", "בריה", "דרב", "אידי"]) else
  if p = «rav-ashi» then decide ((context30bp12.drop 1).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «abba-elazar-b-gimmel» then decide ((context30bp13.drop 9).take 4 = ["אבא", "אלעזר", "בן", "גמלא"]) else
  false

theorem otherPlace (t k : Bool) :
    (inPassage «rav-mesharshiya-b-rav-idi» = true ∧
     (words.drop 0).take 7 = ["וכי", "נחשדו", "חברים", "לתרום", "שלא", "מן", "המוקף"]) ∧
    ((earlier true t ≠ earlier false t ↔ t = false) ∧ earlier k true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem localAlternative (a k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abba-elazar-b-gimmel» = true ∧
     (context30bp12.drop 47).take 6 = ["כיון", "דקיץ", "תקוני", "תקניה", "בעל", "הבית"] ∧
     (context31ap1.drop 32).take 8 = ["יש", "לו", "רשות", "לבעל", "הבית", "לתרום", "תרומת", "מעשר:"] ∧
     (words.drop 3).take 4 = ["לתרום", "שלא", "מן", "המוקף"]) ∧
    ((revised a true ≠ revised a false ↔ a = true) ∧ revised true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.TheDistantTitheObjection

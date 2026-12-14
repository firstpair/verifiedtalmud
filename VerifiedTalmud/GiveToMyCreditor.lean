import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:6–7. The first flag is a sale for sustenance; the writing of its purpose is treated in the paragraph as good advice. He may take them on either ground. The Rabbi Yose whose view the parable explains is written with an abbreviated title and is not named here. -/
namespace Talmud.GiveToMyCreditor
open Catalog

def paragraph6 : List String := ["דאי", "לא", "תימא", "הכי", "הא", "דבעי", "ר'", "יוחנן", "תפשוט", "ליה", "ממתני'", "מוכרת", "למזונות", "שלא", "בבית", "דין", "וכותבת", "אלו", "למזונות", "מכרתי", "אלא", "ממתני'", "ליכא", "למשמע", "מינה", "דעצה", "טובה", "קמ\"ל", "ה\"נ", "עצה", "טובה", "קמ\"ל"]
def paragraph7 : List String := ["א\"נ", "דכולי", "עלמא", "נכסי", "בחזקת", "יתמי", "קיימי", "והיינו", "טעמא", "דר'", "יוסי", "כדאביי", "קשישא", "דאמר", "אביי", "קשישא", "משל", "דר'", "יוסי", "למה", "הדבר", "דומה", "לשכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלוני", "בעל", "חובי", "רצה", "בחובו", "נוטלן", "רצה", "במתנה", "נוטלן"]

def words : List String := paragraph6 ++ paragraph7
abbrev saleValid (forSustenance inCourt : Bool) := forSustenance || inCourt
abbrev takes (asDebt asGift : Bool) := asDebt || asGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «abaye-the-elder» then decide ((words.drop 46).take 2 = ["אביי", "קשישא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye-the-elder» = true ∧
     (words.drop 11).take 9 = ["מוכרת", "למזונות", "שלא", "בבית", "דין", "וכותבת", "אלו", "למזונות", "מכרתי"]) ∧
    (saleValid true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye-the-elder» = true ∧
     (words.drop 63).take 6 = ["רצה", "בחובו", "נוטלן", "רצה", "במתנה", "נוטלן"]) ∧
    (takes d g = true ↔ (d = true ∨ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

end Talmud.GiveToMyCreditor

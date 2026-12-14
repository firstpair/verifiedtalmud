import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:5–8. God told Gabriel to mark the righteous with ink and the wicked with blood. The first flag says the person is righteous, the second that the attribute of justice objected. Only here was a good decree reversed. God answered that a protest would not have been accepted; justice replied that this was known to God, not to them. The flags say the futility was known to God and known to them; only both would excuse them. -/
namespace Talmud.GoodDecreeReversedForJerusalem
open Catalog

def paragraph5 : List String := ["דא\"ר", "אחא", "בר'", "חנינא", "מעולם", "לא", "יצתה", "מדה", "טובה", "מפי", "הקב\"ה", "וחזר", "בה", "לרעה", "חוץ", "מדבר", "זה", "דכתיב", "(יחזקאל", "ט,", "ד)", "ויאמר", "ה'", "אליו", "עבור", "בתוך", "העיר", "בתוך", "ירושלים", "והתוית", "תיו", "על", "מצחות", "האנשים", "הנאנחים", "והנאנקים", "על", "כל", "התועבות", "הנעשות", "בתוכה", "וגו'"]
def paragraph6 : List String := ["א\"ל", "הקב\"ה", "לגבריאל", "לך", "ורשום", "על", "מצחן", "של", "צדיקים", "תיו", "של", "דיו", "שלא", "ישלטו", "בהם", "מלאכי", "חבלה", "ועל", "מצחם", "של", "רשעים", "תיו", "של", "דם", "כדי", "שישלטו", "בהן", "מלאכי", "חבלה"]
def paragraph7 : List String := ["אמרה", "מדת", "הדין", "לפני", "הקב\"ה", "רבש\"ע", "מה", "נשתנו", "אלו", "מאלו", "אמר", "לה", "הללו", "צדיקים", "גמורים", "והללו", "רשעים", "גמורים", "אמרה", "לפניו", "רבש\"ע", "היה", "בידם", "למחות", "ולא", "מיחו"]
def paragraph8 : List String := ["אמר", "לה", "גלוי", "וידוע", "לפני", "שאם", "מיחו", "בהם", "לא", "יקבלו", "מהם", "(אמר)", "לפניו", "רבש\"ע", "אם", "לפניך", "גלוי", "להם", "מי", "גלוי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev inkMark (righteous justiceObjects : Bool) : Bool := righteous && !justiceObjects
abbrev excused (knownToGod knownToThem : Bool) : Bool := knownToGod && knownToThem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 1).take 4 = ["אחא", "בר'", "חנינא", "מעולם"]) else
  if p = «gabriel» then decide ((words.drop 44).take 3 = ["לגבריאל", "לך", "ורשום"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 11).take 6 = ["וחזר", "בה", "לרעה", "חוץ", "מדבר", "זה"]) ∧
    (inkMark true false = true ∧ inkMark true true = false ∧ inkMark false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 111).take 6 = ["אם", "לפניך", "גלוי", "להם", "מי", "גלוי"]) ∧
    (excused true false = false ∧ excused true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoodDecreeReversedForJerusalem

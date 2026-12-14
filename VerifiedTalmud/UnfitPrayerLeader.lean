import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:1–2. Rav Ḥisda explains the empty house as empty of sin; Abaye explains a seemly youth as one without a bad name. Mar Zutra bar Tuviya in Rav’s name applies the verse to a prayer leader. The alternative chain through Rabbi Ḥama and Rabbi Elazar is not linked. -/
namespace Talmud.UnfitPrayerLeader
open Catalog

def paragraph1 : List String := ["היינו", "מטופל", "ואין", "לו", "היינו", "ביתו", "ריקם", "אמר", "רב", "חסדא", "זהו", "שביתו", "ריקם", "מן", "העבירה:", "ופרקו", "נאה", "אמר", "אביי", "זה", "שלא", "יצא", "(לו)", "שם", "רע", "בילדותו"]
def paragraph2 : List String := ["(ירמיהו", "יב,", "ח)", "היתה", "לי", "נחלתי", "כאריה", "ביער", "נתנה", "עלי", "בקולה", "על", "כן", "שנאתיה", "מאי", "נתנה", "עלי", "בקולה", "אמר", "מר", "זוטרא", "בר", "טוביה", "אמר", "רב", "ואמרי", "לה", "אמר", "רבי", "חמא", "אמר", "רבי", "אלעזר", "זה", "שליח", "צבור", "(היורד", "לפני", "התיבה", "שאינו", "הגון):"]

def words : List String := paragraph1 ++ paragraph2
abbrev fit (houseFreeOfSin goodNameInYouth : Bool) := houseFreeOfSin && goodNameInYouth

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 9).take 1 = ["חסדא"]) else
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 45).take 4 = ["מר", "זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 49).take 3 = ["אמר", "רב", "ואמרי"]) else
  false

theorem textualCase (s y : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["זהו", "שביתו", "ריקם", "מן", "העבירה:"] ∧
     (words.drop 23).take 3 = ["שם", "רע", "בילדותו"]) ∧
    (fit s y = true ↔ s = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 6 = ["נתנה", "עלי", "בקולה", "על", "כן", "שנאתיה"]) ∧
    (fit false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.UnfitPrayerLeader

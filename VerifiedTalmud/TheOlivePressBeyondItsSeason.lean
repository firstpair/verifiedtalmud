import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:11. Abaye cites a rule placing Galilee with the other districts. Model the two named production periods separately. A regional exclusion contradicts the cited permission exactly in Galilee during the matching period. Follow the clarification prompted by Rav Adda bar Ahava. Apply the oil-season test to ordinary and deferred production. The late household cannot rely on the regular credibility window, accounting for reserving unpressed olives. -/
namespace Talmud.TheOlivePressBeyondItsSeason
open Catalog

def words : List String := ["אלא", "מחוורתא", "כדשנין", "מעיקרא:"]
def context25ap9 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "הא", "בחרפי", "הא", "באפלי", "א\"ל", "רב", "אדא", "בר", "אהבה", "כגון", "מאי", "כאותן", "של", "בית", "אביך"]
def context25ap10 : List String := ["רב", "יוסף", "אמר", "בגלילא", "שנו", "איתיביה", "אביי", "עבר", "הירדן", "וגליל", "הרי", "הן", "כיהודה", "נאמנין", "על", "היין", "בשעת", "היין", "ועל", "השמן", "בשעת", "השמן", "אבל", "לא", "על", "היין", "בשעת", "השמן", "ולא", "על", "השמן", "בשעת", "היין"]
def context25ap8 : List String := ["ובשעת", "הגיתות", "נאמנין", "אף", "על", "התרומה:", "ורמינהי", "הגומר", "זיתיו", "ישייר", "קופה", "אחת", "ויתננה", "לעני", "כהן"]


def trusted (wine wineTime : Bool) := wine == wineTime
def geographic (wine wineTime galilee : Bool) := trusted wine wineTime && !galilee

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context25ap9.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context25ap9.drop 10).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context25ap10.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((context25ap10.drop 6).take 1 = ["אביי"]) else
  false

theorem objection (w t g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (context25ap10.drop 7).take 6 = ["עבר", "הירדן", "וגליל", "הרי", "הן", "כיהודה"] ∧
     (words.drop 0).take 2 = ["אלא", "מחוורתא"]) ∧
    (geographic w t g ≠ trusted w t ↔ g = true ∧ w = t) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> cases g <;> decide

theorem originalAnswer (regular : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (context25ap8.drop 7).take 5 = ["הגומר", "זיתיו", "ישייר", "קופה", "אחת"] ∧
     (words.drop 2).take 2 = ["כדשנין", "מעיקרא:"]) ∧
    ((trusted false (!regular) = true ↔ regular = true) ∧ trusted false false ≠ trusted false true) := by
  refine ⟨by decide, ?_⟩
  cases regular <;> decide

end Talmud.TheOlivePressBeyondItsSeason

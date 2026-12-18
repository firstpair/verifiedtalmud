import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 54a:12–14. The first flag marks the bride still in her father’s house, as in the wilderness; the second a divorce. Once in her husband’s home, and not divorced, she is not reserved, so the sacred objects could be shown. That happened after the exile, which is like a divorce: she returns to her first reserve. -/
namespace Talmud.BrideInHerFathersHouse
open Catalog

def paragraph12 : List String := ["מתיב", "רב", "חסדא", "(במדבר", "ד,", "כ)", "ולא", "יבואו", "לראות", "כבלע", "את", "הקדש", "ואמר", "רב", "יהודה", "אמר", "רב", "בשעת", "הכנסת", "כלים", "לנרתק", "שלהם"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "משל", "לכלה", "כל", "זמן", "שהיא", "בבית", "אביה", "צנועה", "מבעלה", "כיון", "שבאתה", "לבית", "חמיה", "אינה", "צנועה", "מבעלה"]
def paragraph14 : List String := ["מתיב", "רב", "חנא", "בר", "רב", "קטינא", "מעשה", "בכהן", "אחד", "שהיה", "מתעסק", "וכו'", "אמר", "ליה", "נתגרשה", "קא", "אמרת", "נתגרשה", "חזרו", "לחיבתה", "הראשונה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev reserved (inFathersHouse divorced : Bool) := inFathersHouse || divorced

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "חסדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 5 = ["ואמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 15).take 3 = ["אמר", "רב", "בשעת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 4 = ["אמר", "רב", "נחמן", "משל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hana-b-rav-ketina» then decide ((paragraph14.drop 1).take 5 = ["רב", "חנא", "בר", "רב", "קטינא"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rav-hana-b-rav-ketina» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 7 = ["כיון", "שבאתה", "לבית", "חמיה", "אינה", "צנועה", "מבעלה"]) ∧
    (reserved f false = true ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (participant «rav-hana-b-rav-ketina» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 58).take 4 = ["נתגרשה", "חזרו", "לחיבתה", "הראשונה"]) ∧
    (reserved f true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BrideInHerFathersHouse

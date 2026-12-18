import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 122a:19–20. The second flag marks a camel that has already carried a burden. Rabbi Yishmael bar Abba quotes Rabbi Yehoshua ben Levi directly; Ravin bar Ḥinnana quotes Ulla, who quotes Rabbi Yehoshua ben Levi. -/
namespace Talmud.YoungCamelUntilItCarries
open Catalog

def paragraph19 : List String := ["יתיב", "ר\"ל", "וקמיבעיא", "ליה", "כמה", "גמל", "הרכה", "א\"ל", "רבי", "ישמעאל", "בר", "אבא", "הכי", "א\"ר", "יהושע", "בן", "לוי", "כל", "זמן", "שלא", "טענה", "א\"ל", "תיב", "לקבלי"]
def paragraph20 : List String := ["יתיב", "רבי", "זירא", "וקמיבעיא", "ליה", "כמה", "גמל", "הרכה", "א\"ל", "רבין", "בר", "חיננא", "הכי", "אמר", "עולא", "א\"ר", "יהושע", "בן", "לוי", "כל", "זמן", "שלא", "טענה", "הוה", "קתני", "לה", "א\"ל", "חדא", "הויא", "לך", "אמרת"]

def words : List String := paragraph19 ++ paragraph20
abbrev softHide (camel carriedBurden : Bool) := camel && !carriedBurden
abbrev sourceOf (reporter : Person) : Option Person := if reporter = «rabbi-yishmael-b-abba» ∨ reporter = «ulla» then some «rabbi-yehoshua-b-levi» else if reporter = «ravin-b-hinnana» then some «ulla» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-abba» then decide ((words.drop 9).take 3 = ["ישמעאל", "בר", "אבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 9 = ["יהושע", "בן", "לוי", "כל", "זמן", "שלא", "טענה", "א\"ל", "תיב"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["רבי", "זירא"]) else
  if p = «ravin-b-hinnana» then decide ((words.drop 33).take 3 = ["רבין", "בר", "חיננא"]) else
  if p = «ulla» then decide ((words.drop 37).take 2 = ["אמר", "עולא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((paragraph19.drop 1).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-shimon-b-lakish» = true) ∧
    ((inPassage «rabbi-yishmael-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «ravin-b-hinnana» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 17).take 4 = ["כל", "זמן", "שלא", "טענה"]) ∧
    (softHide true c = true ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (participant «rabbi-shimon-b-lakish» = true) ∧
    ((inPassage «rabbi-yishmael-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «ravin-b-hinnana» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 36).take 3 = ["הכי", "אמר", "עולא"]) ∧
    (sourceOf «ravin-b-hinnana» = some «ulla» ∧ sourceOf «ulla» = some «rabbi-yehoshua-b-levi» ∧ sourceOf «rabbi-yishmael-b-abba» = some «rabbi-yehoshua-b-levi»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoungCamelUntilItCarries

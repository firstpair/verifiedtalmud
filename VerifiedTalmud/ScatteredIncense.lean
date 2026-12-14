import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:16–18. A true flag marks remains of a burnt offering and a false flag incense. The verse speaks of what the fire consumes of the burnt offering. -/
namespace Talmud.ScatteredIncense
open Catalog

def paragraph16 : List String := ["רבי", "אלעזר", "מתני", "לה", "מבוא", "השמש", "ומוקים", "לה", "בפוקעין", "וכן", "כי", "אתא", "רב", "דימי", "אמר", "רבי", "ינאי", "בפוקעין"]
def paragraph17 : List String := ["ומי", "אמר", "רבי", "ינאי", "הכי", "והא", "א\"ר", "ינאי", "קטרת", "שפקעה", "מעל", "גבי", "המזבח", "אפילו", "קרטין", "שבה", "אין", "מחזירין", "אותן", "ותני", "רב", "חנינא", "בר", "מניומי", "בדבי", "ר\"א", "בן", "יעקב", "(ויקרא", "ו,", "ג)", "אשר", "תאכל", "האש", "את", "העולה", "על", "המזבח", "עיכולי", "עולה", "אתה", "מחזיר", "ואי", "אתה", "מחזיר", "עיכולי", "קטרת", "סמי", "מיכן", "קטרת"]
def paragraph18 : List String := ["א\"ר", "אסי", "כי", "פשיט", "רבי", "אלעזר", "במנחות", "בעי", "הכי", "(בעי", "ר'", "אלעזר)", "קומץ", "שסידרו", "וסידר", "עליו", "את", "המערכה", "מהו", "דרך", "הקטרה", "בכך", "או", "אין", "דרך", "הקטרה", "בכך", "תיקו:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev returned (burntOffering : Bool) := burntOffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rav-dimi» then decide ((words.drop 13).take 1 = ["דימי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 16).take 1 = ["ינאי"]) else
  if p = «rav-hanina-b-minyomi» then decide ((words.drop 39).take 3 = ["חנינא", "בר", "מניומי"]) else
  if p = «rav-assi» then decide ((words.drop 69).take 1 = ["אסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-hanina-b-minyomi» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 26).take 11 = ["קטרת", "שפקעה", "מעל", "גבי", "המזבח", "אפילו", "קרטין", "שבה", "אין", "מחזירין", "אותן"]) ∧
    (returned b = false ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-hanina-b-minyomi» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 56).take 9 = ["עיכולי", "עולה", "אתה", "מחזיר", "ואי", "אתה", "מחזיר", "עיכולי", "קטרת"]) ∧
    (returned true = true ∧ returned false = false ∧ (returned a ≠ returned b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ScatteredIncense

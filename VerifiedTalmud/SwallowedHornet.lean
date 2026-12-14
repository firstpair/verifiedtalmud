import VerifiedTalmud.Catalog
/-! 70a:4–5. A quarter measure is one of four equal parts of the unit. The remedy is said only to prolong life briefly. Count eating ox meat with turnips and sleeping in the moonlight. The dates in the month of the solstice are given with numeral letters and are not modeled. -/
namespace Talmud.SwallowedHornet
open Catalog

def paragraph4 : List String := ["אמר", "רב", "אידי", "בר", "אבין", "האי", "מאן", "דבלע", "זיבורא", "מיחייא", "לא", "חיי", "אדהכי", "והכי", "נשקיה", "רביעתא", "דחלא", "שמזג", "אפשר", "דחיי", "פורתא", "ומפקיד", "לביתיה"]
def paragraph5 : List String := ["א\"ר", "יהושע", "בן", "לוי", "אכל", "בשר", "שור", "בלפת", "ולן", "בלבנה", "בלילי", "י\"ד", "או", "ט\"ו", "בתקופת", "תמוז", "אחזתו", "אחילו"]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rav-idi-b-avin-(i)» then decide ((words.drop 2).take 3 = ["אידי", "בר", "אבין"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 24).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (u q : Nat) :
    (inPassage «rav-idi-b-avin-(i)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 14).take 4 = ["נשקיה", "רביעתא", "דחלא", "שמזג"]) ∧
    (u = 4 * q → q = 1 → u = 4 ∧ q < u) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-idi-b-avin-(i)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 27).take 6 = ["אכל", "בשר", "שור", "בלפת", "ולן", "בלבנה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SwallowedHornet

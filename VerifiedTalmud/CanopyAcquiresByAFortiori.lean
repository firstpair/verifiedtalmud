import VerifiedTalmud.Catalog
/-! 5a:16–17. First flag: the canopy lets her eat teruma; second: money, which does not, acquires her. Then the canopy all the more so. First flag: she is betrothed to a priest; second: the rabbinic decree. By Torah law a betrothed Israelite woman eats teruma; only the Sages’ decree stops her. -/
namespace Talmud.CanopyAcquiresByAFortiori
open Catalog

def paragraph16 : List String := ["אמר", "רב", "הונא", "חופה", "קונה", "מקל", "וחומר", "ומה", "כסף", "שאינו", "מאכיל", "בתרומה", "קונה", "חופה", "שמאכלת", "בתרומה", "אינו", "דין", "שתקנה"]
def paragraph17 : List String := ["וכסף", "אינו", "מאכיל", "והאמר", "עולא", "דבר", "תורה", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "שנאמר", "(ויקרא", "כב,", "יא)", "וכהן", "כי", "יקנה", "נפש", "קנין", "כספו", "והאי", "קנין", "כספו", "הוא"]

def words : List String := paragraph16 ++ paragraph17
abbrev acquires (letsEatTeruma moneyAcquires : Bool) : Bool := letsEatTeruma && moneyAcquires
abbrev eatsByTorah (betrothedToPriest rabbinicDecree : Bool) : Bool := betrothedToPriest && !rabbinicDecree

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «ulla» then decide ((words.drop 23).take 1 = ["עולא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 13).take 6 = ["חופה", "שמאכלת", "בתרומה", "אינו", "דין", "שתקנה"]) ∧
    (acquires true true = true ∧ acquires true false = false ∧ acquires false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 24).take 7 = ["דבר", "תורה", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה"]) ∧
    (eatsByTorah true false = true ∧ eatsByTorah true true = false ∧ eatsByTorah false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CanopyAcquiresByAFortiori

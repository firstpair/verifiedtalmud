import VerifiedTalmud.Catalog
/-! 5a:4–5. Rav Avira sometimes cites Rav Asi and sometimes Rav Ami. The record lists the three patriarchs named with the verses of “all”. The sages who transmit the teaching are not on that list. -/
namespace Talmud.HaughtinessDiminished
open Catalog

def paragraph4 : List String := ["דרש", "רב", "עוירא", "זמנין", "אמר", "לה", "משמיה", "דרב", "אסי", "וזמנין", "אמר", "לה", "משמיה", "דרב", "אמי", "כל", "אדם", "שיש", "בו", "גסות", "הרוח", "לסוף", "מתמעט", "שנאמר", "(איוב", "כד,", "כד)", "רומו", "מעט", "ושמא", "תאמר", "ישנו", "בעולם", "ת\"ל", "ואיננו"]
def paragraph5 : List String := ["ואם", "חוזר", "בו", "נאסף", "בזמנו", "כאברהם", "אבינו", "שנאמר", "(איוב", "כד,", "כד)", "והומכו", "ככל", "יקפצון", "כאברהם", "יצחק", "ויעקב", "דכתיב", "בהו", "(בראשית", "כד,", "א)", "בכל", "(בראשית", "כז,", "לג)", "מכל", "(בראשית", "לג,", "יא)", "כל", "ואם", "לאו", "(איוב", "כד,", "כד)", "וכראש", "שבולת", "ימלו"]

def words : List String := paragraph4 ++ paragraph5
abbrev named (p : Person) : Bool := p = «abraham» || p = «isaac» || p = «jacob»

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 2).take 1 = ["עוירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 8).take 1 = ["אסי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 14).take 1 = ["אמי"]) else
  if p = «abraham» then decide ((words.drop 49).take 2 = ["כאברהם", "יצחק"]) else
  if p = «isaac» then decide ((words.drop 50).take 2 = ["יצחק", "ויעקב"]) else
  if p = «jacob» then decide ((words.drop 51).take 1 = ["ויעקב"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 3).take 12 = ["זמנין", "אמר", "לה", "משמיה", "דרב", "אסי", "וזמנין", "אמר", "לה", "משמיה", "דרב", "אמי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 49).take 3 = ["כאברהם", "יצחק", "ויעקב"]) ∧
    (named «abraham» = true ∧ named «isaac» = true ∧ named «jacob» = true ∧ named «rav-avira» = false ∧ named «rabbi-assi» = false ∧ named «rabbi-ammi» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaughtinessDiminished

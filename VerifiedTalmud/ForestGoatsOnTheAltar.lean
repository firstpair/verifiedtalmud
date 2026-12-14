import VerifiedTalmud.Catalog
/-! 80a:13–14. Deuteronomy 14:4–5 lists three domestic animals (ox, sheep, goat) and seven wild ones. Rav Hamnuna, who opens the chain, is left unnamed because the catalog has two of that name. The first flag marks a detail stated first, the second a generalization after it; detail then generalization extends the list beyond the detail. -/
namespace Talmud.ForestGoatsOnTheAltar
open Catalog

def paragraph13 : List String := ["אמר", "ר'", "זירא", "א\"ר", "ספרא", "אמר", "רב", "המנונא", "הני", "עזי", "דבאלא", "כשרות", "לגבי", "מזבח", "סבר", "לה", "כי", "הא", "דאמר", "ר'", "יצחק", "עשר", "בהמות", "מנה", "הכתוב", "ותו", "לא"]
def paragraph14 : List String := ["והני", "מדלא", "קחשיב", "להו", "בהדי", "חיות", "ש\"מ", "דעז", "נינהו", "מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "ואימא", "(דברים", "יד,", "ה)", "איל", "וצבי", "פרט", "כל", "בהמה", "כלל"]

def words : List String := paragraph13 ++ paragraph14
abbrev listed (domestic wild : Nat) : Nat := domestic + wild
abbrev mayExceed (detailFirst generalAfter : Bool) : Bool := detailFirst && generalAfter

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rav-safra» then decide ((words.drop 4).take 4 = ["ספרא", "אמר", "רב", "המנונא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 20).take 3 = ["יצחק", "עשר", "בהמות"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 38).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 21).take 6 = ["עשר", "בהמות", "מנה", "הכתוב", "ותו", "לא"]) ∧
    (listed 3 7 = 10 ∧ listed 3 8 ≠ 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 46).take 6 = ["איל", "וצבי", "פרט", "כל", "בהמה", "כלל"]) ∧
    (mayExceed true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ForestGoatsOnTheAltar

import VerifiedTalmud.Catalog
/-! 26a:8–9. One may not separate tithe for it from other produce unless it has fermented. Flags: fermented; separating from the same batch. Rabbi Elazar, who disputes an Amora, is the Amora rabbi-elazar-b-pedat. Before fermenting it may be exempt; separating from elsewhere might take from the obligated for the exempt or the reverse, so only from itself. -/
namespace Talmud.SeparatingFromElsewhereForTemed
open Catalog

def paragraph8 : List String := ["ופליגא", "דרבי", "אלעזר", "דא\"ר", "אלעזר", "הכל", "מודים", "שאין", "מפרישין", "עליו", "ממקום", "אחר", "אא\"כ", "החמיץ"]
def paragraph9 : List String := ["קסבר", "בלא", "החמיץ", "מחלוקת", "ועד", "כאן", "לא", "מחייב", "רבי", "יהודה", "אלא", "מיניה", "וביה", "אבל", "מעלמא", "לא", "דלמא", "אתי", "לאפרושי", "מן", "החיוב", "על", "הפטור", "ומן", "הפטור", "על", "החיוב:"]

def words : List String := paragraph8 ++ paragraph9
abbrev fromElsewhere (fermented sameBatch : Bool) := sameBatch || fermented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["דא\"ר", "אלעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 7 = ["הכל", "מודים", "שאין", "מפרישין", "עליו", "ממקום", "אחר"]) ∧
    (fromElsewhere f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["אלא", "מיניה", "וביה", "אבל", "מעלמא", "לא"]) ∧
    (fromElsewhere false true = true ∧ fromElsewhere false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparatingFromElsewhereForTemed

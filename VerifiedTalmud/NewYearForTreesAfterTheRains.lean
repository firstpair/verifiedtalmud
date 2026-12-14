import VerifiedTalmud.Catalog
/-! 14a:9–10. The first flag records that most of the year’s rains have fallen, the second that most of the winter season is still ahead. The explanation reads the reason as “even though”: the season still ahead does not delay the new year once the rains have mostly fallen. -/
namespace Talmud.NewYearForTreesAfterTheRains
open Catalog

def paragraph9 : List String := ["באחד", "בשבט", "ר\"ה", "לאילן:", "מ\"ט", "אמר", "רבי", "אלעזר", "א\"ר", "אושעיא", "הואיל", "ויצאו", "רוב", "גשמי", "שנה", "ועדיין", "רוב", "תקופה", "מבחוץ"]
def paragraph10 : List String := ["מאי", "קאמר", "ה\"ק", "אע\"פ", "שרוב", "תקופה", "מבחוץ", "הואיל", "ויצאו", "רוב", "גשמי", "שנה"]

def words : List String := paragraph9 ++ paragraph10
abbrev treeYearTurns (mostRainsPast mostSeasonAhead : Bool) := mostRainsPast || (mostRainsPast && mostSeasonAhead)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 9).take 2 = ["אושעיא", "הואיל"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 9 = ["הואיל", "ויצאו", "רוב", "גשמי", "שנה", "ועדיין", "רוב", "תקופה", "מבחוץ"]) ∧
    (treeYearTurns r s = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 23).take 4 = ["שרוב", "תקופה", "מבחוץ", "הואיל"]) ∧
    (treeYearTurns true true = true ∧ treeYearTurns false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewYearForTreesAfterTheRains

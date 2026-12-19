import VerifiedTalmud.Catalog
/-! 34a:12. On the eve of Shabbat in the sabbatical year, Rabbi Eliezer permits the declaration over stored fruit described at 34b:1. Assume a declaration in either case. The Sages also require marking and specifying the bounds. -/
namespace Talmud.StoredFruitDesignation
open Catalog

def words : List String := ["מתני׳", "ועוד", "אמר", "רבי", "אליעזר", "עומד", "אדם", "על", "המוקצה"]

def context34bp1 : List String := ["ערב", "שבת", "בשביעית", "ואומר", "מכאן", "אני", "אוכל", "למחר", "וחכמים", "אומרים", "עד", "שירשום", "ויאמר", "מכאן", "ועד", "כאן:"]
def sufficient (eliezer boundedMark : Bool) : Bool := eliezer || boundedMark

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 4 = ["עומד", "אדם", "על", "המוקצה"]) ∧
    ((context34bp1.drop 3).take 13 = ["ואומר", "מכאן", "אני", "אוכל", "למחר", "וחכמים", "אומרים", "עד", "שירשום", "ויאמר", "מכאן", "ועד", "כאן:"] ∧ (sufficient true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (eliezer boundedMark : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 4 = ["עומד", "אדם", "על", "המוקצה"]) ∧
    ((context34bp1.drop 3).take 13 = ["ואומר", "מכאן", "אני", "אוכל", "למחר", "וחכמים", "אומרים", "עד", "שירשום", "ויאמר", "מכאן", "ועד", "כאן:"] ∧ (sufficient eliezer boundedMark = false ↔ eliezer = false ∧ boundedMark = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases eliezer <;> cases boundedMark <;> decide

end Talmud.StoredFruitDesignation

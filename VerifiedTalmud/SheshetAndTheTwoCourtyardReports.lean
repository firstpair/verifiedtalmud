import VerifiedTalmud.Catalog
/-! 12a:8–9. In a threshold model where additional strips do not invalidate the partition, one strip is the only number that satisfies the anonymous teaching but falls short of Rabbi’s requirement. Rav Naḥman bar Yitzḥak identifies the party agreeing with Rabbi Eliezer. Adding a single strip makes the two tests agree precisely for courtyards that already had at least one. -/
namespace Talmud.SheshetAndTheTwoCourtyardReports
open Catalog

def paragraph8 : List String := ["אמר", "רב", "ששת", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "מודים", "חכמים", "לרבי", "אליעזר", "בפסי", "חצר", "ורב", "נחמן", "אמר", "הלכה", "כר'", "אליעזר", "בפסי", "חצר"]
def paragraph9 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מאן", "מודים", "ר'", "הלכה", "מכלל", "דפליגי", "[מאן", "פליג", "עליה]", "רבנן", "דתניא", "חצר", "ניתרת", "בפס", "אחד", "רבי", "אומר", "בשני", "פסין"]

def words : List String := paragraph8 ++ paragraph9
def permitted (two : Bool) (n : Nat) := if two then 2 ≤ n else 1 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 4).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["רב", "מודים"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 2 = ["ורב", "נחמן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 25).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 40).take 4 = ["חצר", "ניתרת", "בפס", "אחד"] ∧
     (words.drop 44).take 4 = ["רבי", "אומר", "בשני", "פסין"]) ∧
    ((permitted false n ∧ ¬ permitted true n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [permitted]; omega

theorem consequence (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 6 = ["מודים", "חכמים", "לרבי", "אליעזר", "בפסי", "חצר"] ∧
     (words.drop 32).take 3 = ["הלכה", "מכלל", "דפליגי"] ∧
     (words.drop 44).take 4 = ["רבי", "אומר", "בשני", "פסין"]) ∧
    ((permitted true (n+1) ↔ permitted false (n+1)) ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  simp [permitted] <;> omega

end Talmud.SheshetAndTheTwoCourtyardReports

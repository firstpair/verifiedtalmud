import VerifiedTalmud.Catalog
/-! 15b:1. Rabbi Yosei cites Ezra. Count twelve bulls, ninety-nine rams in this Hebrew witness, seventy-seven lambs and twelve goats, without resolving the classification of the goats. The accompanying English translation reads ninety-six rams. Holding the other three counts fixed gives a total lower by three. -/
namespace Talmud.TheReturnedExilesOfferingCounts
open Catalog

def words : List String := ["והתניא", "כיוצא", "בו", "א\"ר", "יוסי", "(עזרא", "ח,", "לה)", "והבאים", "מהשבי", "בני", "הגולה", "הקריבו", "עולות", "פרים", "(בני", "בקר)", "שנים", "עשר", "אילים", "תשעים", "ותשעה", "כבשים", "שבעים", "ושבעה", "שעירי", "חטאת", "שנים", "עשר", "הכל", "עולה", "לה'"]

abbrev animals67 (rams : Nat) := 12 + rams + 77 + 12
abbrev hebrewRams67 := if (words.drop (words.idxOf "אילים" + 1)).take 2 = ["תשעים","ותשעה"] then 90 + 9 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 4).take 1 = ["יוסי"]) else
  if p = «ezra» then decide ((words.drop 5).take 1 = ["(עזרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 14).take 15 = ["פרים", "(בני", "בקר)", "שנים", "עשר", "אילים", "תשעים", "ותשעה", "כבשים", "שבעים", "ושבעה", "שעירי", "חטאת", "שנים", "עשר"]) ∧
    (hebrewRams67 = 99 ∧ animals67 hebrewRams67 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 19).take 3 = ["אילים", "תשעים", "ותשעה"] ∧
     (words.drop 22).take 3 = ["כבשים", "שבעים", "ושבעה"]) ∧
    (animals67 96 = 197 ∧ animals67 96 + 3 = animals67 hebrewRams67) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReturnedExilesOfferingCounts

import VerifiedTalmud.Catalog
/-! 11a:11. Within Nisan the occasion described by Rav Yehuda depends on seeing trees in bloom. The blessing praises the trees given for human enjoyment. This tests the stated scenario without deciding rules for other months. -/
namespace Talmud.TheRadianceOfFloweringTrees
open Catalog

def words : List String := ["ואידך", "נמי", "הכתיב", "בחדש", "זיו", "ההוא", "דאית", "ביה", "זיוא", "לאילני", "דאמר", "רב", "יהודה", "האי", "מאן", "דנפק", "ביומי", "ניסן", "וחזי", "אילני", "דמלבלבי", "אומר", "ברוך", "שלא", "חיסר", "מעולמו", "כלום", "וברא", "בו", "בריות", "טובות", "ואילנות", "טובות", "להתנאות", "בהן", "בני", "אדם"]

abbrev treeOccasion (nisan seesBloom : Bool) := nisan && seesBloom

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 5 = ["ההוא", "דאית", "ביה", "זיוא", "לאילני"] ∧
     (words.drop 15).take 6 = ["דנפק", "ביומי", "ניסן", "וחזי", "אילני", "דמלבלבי"]) ∧
    (treeOccasion true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 6 = ["אומר", "ברוך", "שלא", "חיסר", "מעולמו", "כלום"] ∧
     (words.drop 31).take 6 = ["ואילנות", "טובות", "להתנאות", "בהן", "בני", "אדם"]) ∧
    (treeOccasion n false = false ∧ treeOccasion true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheRadianceOfFloweringTrees

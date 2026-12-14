import VerifiedTalmud.Catalog
/-! 81a:10–12. A true flag means the husband is alive. Rava sends the question to Abaye through Rav Shemaya bar Zeira. A true flag marks a priest, who may not remarry his divorcee and must persuade her at a feast. This is the answer Sumkhos gave. -/
namespace Talmud.SellingTheBrothersProperty
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אשי", "יבם", "נמי", "כאחר", "דמי:"]
def paragraph11 : List String := ["שלח", "ליה", "רבא", "לאביי", "ביד", "רב", "שמעיה", "בר", "זירא", "ומי", "נתנה", "כתובה", "לגבות", "מחיים"]
def paragraph12 : List String := ["והתניא", "ר'", "אבא", "אומר", "שאלתי", "את", "סומכוס", "הרוצה", "שימכור", "בנכסי", "אחיו", "כיצד", "הוא", "עושה", "אם", "כהן", "הוא", "יעשה", "סעודה", "ויפייס", "אם", "ישראל", "הוא", "מגרש", "בגט", "ויחזיר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev collectible (husbandAlive : Bool) := !husbandAlive
abbrev divorcesAndRemarries (priest : Bool) := !priest

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["רבא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["לאביי"]) else
  if p = «rav-shemaya-b-zeeira» then decide ((words.drop 13).take 3 = ["שמעיה", "בר", "זירא"]) else
  if p = «sumkhos» then decide ((words.drop 27).take 1 = ["סומכוס"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shemaya-b-zeeira» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 16).take 5 = ["ומי", "נתנה", "כתובה", "לגבות", "מחיים"]) ∧
    (collectible a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shemaya-b-zeeira» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 35).take 12 = ["אם", "כהן", "הוא", "יעשה", "סעודה", "ויפייס", "אם", "ישראל", "הוא", "מגרש", "בגט", "ויחזיר"]) ∧
    (divorcesAndRemarries p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SellingTheBrothersProperty

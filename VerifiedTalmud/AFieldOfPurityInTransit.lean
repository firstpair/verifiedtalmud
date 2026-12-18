import VerifiedTalmud.Catalog
/-! 30b:18–19. Assume an enclosure otherwise sufficient. The prior paragraph attributes the restrictive position to Rabbi Yehuda HaNasi and the permissive one to Rabbi Yosei son of Rabbi Yehuda. This introduces Rabbi Yehuda’s separate baraita, completed at 31a:1. Test the proposed carriage route, leaving the purity of the food itself separate. -/
namespace Talmud.AFieldOfPurityInTransit
open Catalog

def paragraph18 : List String := ["במאי", "קמיפלגי", "מ\"ס", "אהל", "זרוק", "לאו", "שמיה", "אהל", "ומ\"ס", "אהל", "זרוק", "שמיה", "אהל"]
def paragraph19 : List String := ["והא", "דתניא", "רבי", "יהודה", "אומר"]

def words : List String := paragraph18 ++ paragraph19
abbrev shield1343 (mobileCounts moving : Bool) := !moving || mobileCounts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 11 = ["מ\"ס", "אהל", "זרוק", "לאו", "שמיה", "אהל", "ומ\"ס", "אהל", "זרוק", "שמיה", "אהל"]) ∧
    (shield1343 false m ≠ shield1343 true m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (rule : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["והא", "דתניא", "רבי", "יהודה", "אומר"]) ∧
    (shield1343 rule true = true ↔ rule = true) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

end Talmud.AFieldOfPurityInTransit
